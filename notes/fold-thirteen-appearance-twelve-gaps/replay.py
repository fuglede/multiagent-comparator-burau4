"""Exact replay for thirteen appearances and twelve odd gaps."""

from math import lcm
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from saturate import records, viable
from third_filter import output_jets, saturated

ROOT = Path(__file__).resolve().parent
SHAPE = '100000000000'
ORDER = 5


def capture(output, *command):
    with output.open('w') as stream:
        run(command, stdout=stream, check=True)


def main():
    with TemporaryDirectory(prefix='burau-thirteen-twelve-') as temp:
        directory = Path(temp)
        for program in ('screen', 'first', 'second', 'higher'):
            libs = [] if program=='screen' else ['-lgmpxx','-lgmp']
            run(['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Wpedantic',
                 '-DBURAU_CYCLIC_ORDER=5', ROOT/f'{program}.cpp',
                 *libs, '-o', directory/program], check=True)
        residues, first, second, cubic_input, cubic_output = (
            directory/name for name in ('residues','first-core','second-core','cubic-in','cubic-out')
        )
        capture(residues,directory/'screen')
        assert len(residues.read_text().splitlines()) == 10045
        capture(first,directory/'first',SHAPE,residues)
        assert len(first.read_text().splitlines()) == 515
        capture(second,directory/'second',SHAPE,first)
        raw=list(records(second))
        assert len(raw)==8
        cases=[]
        with cubic_input.open('w') as file:
            for residues,params,equations in raw:
                reason,params,equations=viable(SHAPE,residues,params,equations,ORDER)
                if reason!='retained':
                    assert reason=='affine contradiction'
                    continue
                scale=lcm(*(x.denominator for row in params for x in row))
                print(*residues,scale,*(int(scale*x) for row in params for x in row),file=file)
                cases.append((residues,params))
        assert len(cases)==4
        capture(cubic_output,directory/'higher',SHAPE,'3',cubic_input)
        for (residues,params),jets in zip(cases,output_jets(cubic_output,ORDER),strict=True):
            reason,_,_=saturated(SHAPE,residues,params,[p for level in jets for p in level if p],3,ORDER)
            assert reason=='vanishing product 0', (residues,reason)
        print('All four cubic checks contain the constant one in the row span')


if __name__ == "__main__":
    main()
