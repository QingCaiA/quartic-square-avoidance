"""Optional Windows launcher. Supply the pinned Lean binary directory and Lake package root."""
import argparse
import ctypes as c
from ctypes import wintypes as w
from pathlib import Path
import os, sys, subprocess, tempfile
if os.name != 'nt':
    raise SystemExit('Windows job required. On other platforms use verify.py directly.')
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--bin',type=Path,required=True)
parser.add_argument('--packages',type=Path,required=True)
parser.add_argument('--record',action='store_true')
args=parser.parse_args()
if not (args.bin/'lean.exe').is_file():raise SystemExit('Missing lean.exe')
os.environ['PATH']=str(args.bin.resolve())+';'+os.environ['PATH']
os.environ['PYTHONUTF8']='1'
os.environ['LEAN_NUM_THREADS']='1'
k=c.WinDLL('kernel32',use_last_error=True)
k.CreateJobObjectW.restype=w.HANDLE
job=k.CreateJobObjectW(None,None)
class Limits(c.Structure):
    _fields_=[('p',c.c_longlong),('j',c.c_longlong),('flags',w.DWORD),('min',c.c_size_t),('max',c.c_size_t),('ap',w.DWORD),('aff',c.c_size_t),('pc',w.DWORD),('sc',w.DWORD),('io',c.c_ulonglong*6),('pm',c.c_size_t),('jm',c.c_size_t),('pp',c.c_size_t),('pj',c.c_size_t)]
l=Limits()
l.flags=512
l.jm=4*1024**3
if not k.SetInformationJobObject(w.HANDLE(job),9,c.byref(l),c.sizeof(l)) or not k.AssignProcessToJobObject(w.HANDLE(job),w.HANDLE(-1)):raise c.WinError(c.get_last_error())
print('Windows Job Object memory cap 4 GiB (total commit)',flush=True)
here=Path(__file__).resolve().parent
command=[sys.executable,'-u',str(here/'verify.py'),'--packages',str(args.packages.resolve())]
if args.record:command.append('--record')
with tempfile.TemporaryDirectory(prefix='quartic-verify-') as tmp:
    os.environ['TEMP']=os.environ['TMP']=tmp
    code=subprocess.call(command,cwd=here)
raise SystemExit(code)
