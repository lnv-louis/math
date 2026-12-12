# Converts permsub192.txt[.gz] to a GAP file: PERMS := [ [id, [images, 1-based]], ... ];
# usage: python3 -B mkgapperms.py permsub192.txt[.gz] perms.g
import gzip, sys
src, dst = sys.argv[1], sys.argv[2]
it = iter(gzip.open(src, 'rt') if src.endswith('.gz') else open(src)); out = open(dst, 'w')
out.write('PERMS := [\n'); first = True
for line in it:
    _, gid, n, deg = line.split(); n = int(n)
    rows = [[int(x) + 1 for x in next(it).split()] for _ in range(n)]
    out.write(('' if first else ',\n') + '[%s,[%s]]' % (gid, ','.join('[' + ','.join(map(str, r)) + ']' for r in rows)))
    first = False
out.write('];\n')
