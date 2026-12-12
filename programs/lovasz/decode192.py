# Inverse of encode192.py: writes the plain word format "W <group> <set index> <S...> | <word>".
# usage: xz -dc words192.enc.xz | python3 -B decode192.py > words192.txt
import sys
for l in sys.stdin:
    h, a, w = l.rstrip('\n').split('|'); a = a.split()
    sys.stdout.write('W ' + h + ' | ' + ' '.join(a[ord(c) - 97] for c in w) + '\n')
