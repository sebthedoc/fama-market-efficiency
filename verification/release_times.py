#!/usr/bin/env python3
"""When each edition was published, to the second, in UTC.

  python3 verification/release_times.py          ask GitHub for the times of all releases, add those that are missing to
                                                 release_times.json, and write them into the pages
  python3 verification/release_times.py --show   only show what is stored, and compare its days with the days of the change log

An edition gets its time only after it has been released, so run this with the commit that adds its DOI. The time is the field
published_at of the release on GitHub, unchanged. An edition without a release there keeps its date alone. A stored time is never
changed: if GitHub says something else, the program stops. "make verify-docs" reads the stored file and needs no network."""
import json, pathlib, re, sys, urllib.request

HERE = pathlib.Path(__file__).resolve().parent
ROOT, FILE = HERE.parent, HERE / 'release_times.json'
API = 'https://api.github.com/repos/sebthedoc/the-price-of-being-right/releases?per_page=100&page=%d'
MONTHS = 'January February March April May June July August September October November December'.split()
TIME = r'\d+ [A-Z][a-z]+ \d{4}(?:, \d\d:\d\d:\d\d UTC)?'
HEAD = {'releases/CHANGELOG.md': re.compile(r'^(## (v\d+\.\d+)(?: \([^)\n]*\))?)(?:, (%s))?$' % TIME, re.M),
        'docs/history.html': re.compile(r'(<h2>(v\d+\.\d+))(?:, (%s))?(?=</h2>)' % TIME)}


def stored():
    return json.loads(FILE.read_text(encoding='utf-8')) if FILE.exists() else {}


def day(iso):
    return '%d %s %s' % (int(iso[8:10]), MONTHS[int(iso[5:7]) - 1], iso[:4])


def words(iso):
    """2026-12-25T16:02:07Z as 25 December 2026, 16:02:07 UTC"""
    if not re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ', iso):
        sys.exit('release_times.json: not a time in UTC: ' + iso)
    return '%s, %s UTC' % (day(iso), iso[11:19])


def headings():
    """(path, text now, text as it should be) of the two pages whose headings name an edition."""
    times = stored()
    for path, pattern in HEAD.items():
        now = (ROOT / path).read_text(encoding='utf-8')
        yield path, now, pattern.sub(lambda m: '%s, %s' % (m[1], words(times[m[2]])) if m[2] in times else m[0], now)


def fetch():
    out, n = {}, 1
    while True:
        with urllib.request.urlopen(urllib.request.Request(API % n, headers={'User-Agent': 'release-times'}), timeout=30) as r:
            page = json.load(r)
        out.update({x['tag_name']: x['published_at'] for x in page if not x['draft'] and x['published_at']})
        if len(page) < 100:
            return out
        n += 1


def main(a):
    times = stored()
    if '--show' not in a:
        new = fetch()
        moved = [v for v in times if v in new and new[v] != times[v]]
        if moved:
            sys.exit('GitHub now gives another time than the stored one for: ' + ', '.join(moved))
        added = sorted(set(new) - set(times))
        times.update(new)
        order = sorted(times, key=lambda v: [int(x) for x in re.findall(r'\d+', v)], reverse=True)
        FILE.write_text(json.dumps({v: times[v] for v in order}, indent=1) + '\n', encoding='utf-8')
        print('added: ' + (', '.join('%s %s' % (v, words(times[v])) for v in added) or 'nothing'))
        import readme_figures
        return readme_figures.main(['--write'])
    log = {m[2]: m[3] for m in HEAD['releases/CHANGELOG.md'].finditer((ROOT / 'releases/CHANGELOG.md').read_text(encoding='utf-8'))}
    for v, t in times.items():
        print(v, words(t), '' if not log.get(v) or log[v].startswith(day(t)) else 'ANOTHER DAY in the change log: ' + log[v])
    for v in log:
        if v not in times:
            print(v, 'no release on GitHub')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
