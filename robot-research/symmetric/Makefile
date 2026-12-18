# PREFIX should contain nauty (libnautyL1) and CaDiCaL headers and libraries.
PREFIX ?= /usr
CXXFLAGS ?= -O2 -march=native -std=c++17 -Wall
ks: ks.cpp
	$(CXX) $(CXXFLAGS) -I$(PREFIX)/include -o $@ $< \
		-L$(PREFIX)/lib/x86_64-linux-gnu -l:libnautyL1.a -l:libcadical.a
kssym: kssym.cpp
	$(CXX) $(CXXFLAGS) -I$(PREFIX)/include -o $@ $< \
		-L$(PREFIX)/lib/x86_64-linux-gnu -l:libnautyL1.a -l:libcadical.a
