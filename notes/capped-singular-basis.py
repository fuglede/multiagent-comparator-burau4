"""An optional exact rational basis engine for the weighted jet replay."""

from dataclasses import dataclass
from re import fullmatch
from subprocess import run

from sympy import Poly, QQ, symbols, sympify
from sympy.printing.str import StrPrinter


class SingularPrinter(StrPrinter):
    def _print_Mul(self, expression):
        coefficient, rest = expression.as_coeff_Mul(rational=True)
        if coefficient.is_Rational and coefficient.q != 1:
            return f'({coefficient})*({self._print(rest)})'
        return super()._print_Mul(expression)


@dataclass(frozen=True)
class RationalBasis:
    equations: tuple
    gens: tuple
    order: str

    def __iter__(self):
        return iter(self.equations)


def groebner(equations, *generators, order, domain, executable='Singular', saturated_by=None):
    if domain != QQ or str(order) != 'grevlex':
        raise ValueError('The replay uses rational coefficients and graded reverse lexicographic order.')
    names = symbols(f'w:{len(generators)}')
    rename = dict(zip(generators, names))
    restore = {str(name): variable for variable, name in rename.items()}
    printer = SingularPrinter()

    def format_polynomial(expression):
        return printer.doprint(sympify(expression).xreplace(rename)).replace('**', '^')

    polynomial_text = ',\n'.join(map(format_polynomial, equations))
    localization = ''
    if saturated_by is not None:
        inverse, denominator = saturated_by
        localization = f'''
poly normalization = {format_polynomial(denominator)};
normalization = reduce(normalization, result);
ideal localized = result, {format_polynomial(inverse)}*normalization-1;
result = std(localized);
'''
    script = f'''
ring r = 0,({','.join(restore)}),dp;
short=0;
option(redSB);
ideal source = {polynomial_text or '0'};
ideal result = std(source);
{localization}
print("BEGIN");
for (int j=1; j<=size(result); j++) {{ print(string(result[j])); }}
print("END");
quit;
'''
    response = run([executable, '--quiet', '--no-rc', '--no-shell'], input=script, encoding='ascii',
                   capture_output=True, check=True)
    lines = response.stdout.strip().splitlines()
    if not lines or lines[0] != 'BEGIN' or lines[-1] != 'END':
        raise RuntimeError(f'Unexpected Singular output: {response.stdout} {response.stderr}')
    polynomials = []
    for line in lines[1:-1]:
        if not fullmatch(r'[w\d\^+*/ -]+', line):
            raise RuntimeError(f'Unexpected Singular polynomial: {line}')
        poly = Poly(sympify(line.replace('^', '**'), locals=restore), *generators, domain=QQ)
        polynomials.append(poly.mul_ground(1/poly.LC(order='grevlex')).as_expr())
    return RationalBasis(tuple(reversed(polynomials)), generators, 'grevlex')
