"""All-supported outside bases for the checker of 049p."""
import contextlib
import io
with contextlib.redirect_stdout(io.StringIO()):
    from ck_projection import frames

for d in sorted(frames):
    for t in sorted(frames[d]):
        print(d)
        for u,w in t:
            print(*u,*w)
