"""Restrict the order-18 context search to two specified normals."""
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def insert_hooks():
    code = (ROOT/'active-audit'/'classify.cpp').read_text()
    hooks = [
        ('struct Cover {',
         '#include "pair_normals.hpp"\nstruct Cover {'),
        ('if (!seen.insert(key(g,n)).second) return;',
         'if (!two_groups(g,n,k) || !seen.insert(key(g,n)).second) return;'),
        ('if (!acyclic() || !ordered(free,chosen)) return;',
         'if (!two_groups(g,n,k) || !acyclic() || !ordered(free,chosen)) return;'),
        ('if (!Bounds(g,n,k).survives()) return;',
         'if (!two_normals(g,n,k)) return;'),
        ('survivors+=stats.left;',
         'survivors+=stats.left;\n        std::cout << "groups " << group_tests << " unique " << unique_trials << std::endl;')
    ]
    for old,new in hooks:
        if code.count(old) != 1:
            raise RuntimeError(f'Check context search version at {old}')
        code = code.replace(old,new)
    return code


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    with tempfile.TemporaryDirectory() as t:
        exe = Path(t)/'ctx'
        src = Path(t)/'special.cpp'
        src.write_text(insert_hooks())
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native',
                        '-std=c++20','-DKS_ENUM18','-I',HERE,'-I',ROOT,
                        src,'-o',exe],check=True)
        result = subprocess.run([exe,'18','5','8'],check=True,text=True,
                                stdout=subprocess.PIPE)
        print(result.stdout,end='')
        assert 'SURVIVOR' not in result.stdout


if __name__ == '__main__':
    main()
