"""Run all checks in this directory. No external data or third-party modules."""
from pathlib import Path
import subprocess
import sys
base=Path(__file__).resolve().parent
def run(out,script,*args):
    print('Running',script,*args,flush=True)
    data=subprocess.check_output([sys.executable,'-E','-s','-S',script,*args],cwd=base)
    (base/out).write_bytes(data.replace(b'\r\n',b'\n'))
if __name__=='__main__':
    run("circles132.log","polygon132.py")
    run("ext9.log","extension132.py","2","0")
    run("exact132.log","extension132.py","4","6")
    run("ext12.log","extension132.py","5","10")
    run("second132.log","verify132.py")
    run("comparison.log","compare132.py")
    print((base/'comparison.log').read_text())
