R=/tmp/claude-1016/s/944439037767/scratchpad/root/usr
g++ ${O:--O3} -march=native -std=c++17 -I$R/include -o $2 $1 -L$R/lib/x86_64-linux-gnu -l:libnautyL1.a -l:libcadical.a
