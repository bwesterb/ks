P=/tmp/claude-1016/s/944439037767/scratchpad/root/usr
g++ -O2 -std=c++17 -I$P/include/cadical -I$P/include swap.cpp -o ${1:-swap} $P/lib/x86_64-linux-gnu/libcadical.a
