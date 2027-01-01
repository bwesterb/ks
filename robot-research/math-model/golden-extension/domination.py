"""Print the exact input for domination.cpp."""

from golden import P, ZERO, bases


def write(x):
    print(*(k for v in x for i in v for k in i))


if __name__ == "__main__":
    for x in P.values():
        write((x, ZERO))
    for d, rows in bases().items():
        print(*d, sum(map(len, rows.values())))
        for triples in rows.values():
            for triple in triples:
                for x in triple:
                    write(x)
