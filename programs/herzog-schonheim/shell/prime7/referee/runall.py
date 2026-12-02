import subprocess, sys
import os
D = os.path.dirname(os.path.abspath(__file__)) + "/"
out = open(D + "runall.log", "w")
for g in ["A5", "SL25", "S5", "A5xC2", "A5xC3", "A5xC5", "A5xC4", "A5xV4"]:
    subprocess.run([sys.executable, "-B", D + "fc.py", g], timeout=200, check=True)
    for line in open(D + "fc_" + g + ".log"):
        if not line.startswith(("mu table", "pack table")):
            out.write(line[:400] if len(line) > 400 else line)
    out.write("\n")
out.close()
