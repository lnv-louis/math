# Compact form of the order-192 word file: one line per set,
#   "<group> <set index> <S...>|<alphabet>|<letters>"
# where <alphabet> lists the element indices used by the word (increasing) and
# <letters> spells the word with a = alphabet[0], b = alphabet[1], ...
# usage: python3 -B encode192.py words192.txt > words192.enc
import sys
for l in open(sys.argv[1]):
    h, w = l.split('|'); t = h.split(); w = w.split()
    alpha = sorted(set(w), key=int); pos = {x: i for i, x in enumerate(alpha)}
    sys.stdout.write(' '.join(t[1:]) + '|' + ' '.join(alpha) + '|' + ''.join(chr(97 + pos[x]) for x in w) + '\n')
