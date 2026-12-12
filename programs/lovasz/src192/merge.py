# Merge per-job sets/words (ham + posa) into sets192.txt, words192.txt, uset192.txt (still unsettled), permsub192.txt.
# usage: python3 -B merge.py
import glob
sets = {}
for f in sorted(glob.glob('sets192_[0-9].txt')):
    g = None
    for line in open(f):
        t = line.split()
        if t[0] == 'G': g = int(t[1]); sets.setdefault(g, [])
        elif t[0] == 'S': sets[g].append(tuple(map(int, t[1:])))
words = {}
for f in sorted(glob.glob('words192_[0-9].txt')) + sorted(glob.glob('posa192_*.txt')):
    for line in open(f):
        if line[0] != 'W': continue
        head, w = line.split('|')
        h = head.split(); key = (int(h[1]), tuple(map(int, h[3:])))
        words.setdefault(key, w.strip())
idx = 0; nmiss = 0
with open('sets192.txt', 'w') as fs, open('words192.txt', 'w') as fw, open('uset192.txt', 'w') as fu:
    for g in sorted(sets):
        fs.write('G %d\n' % g); ug = []
        for s in sets[g]:
            idx += 1
            fs.write('S ' + ' '.join(map(str, s)) + '\n')
            if (g, s) in words: fw.write('W %d %d %s | %s\n' % (g, idx, ' '.join(map(str, s)), words[(g, s)]))
            else: ug.append(s); nmiss += 1
        if ug:
            fu.write('G %d\n' % g)
            for s in ug: fu.write('S ' + ' '.join(map(str, s)) + '\n')
keep = set(sets); out = open('permsub192.txt', 'w'); on = False
for line in open('perm192_all.txt'):
    if line[0] == 'G': on = int(line.split()[1]) in keep
    if on: out.write(line)
out.close()
print('groups', len(sets), 'sets', idx, 'words', idx - nmiss, 'unsettled', nmiss)
