# native checker and compiler on the m6 · 28 december 2026

the parent is `029ad81f81eb97f81750591e50a3050c1714f073`. the 31 compiler modules and 12 library files pack to 749,490 bytes. the unsigned compiler is 2,277,400 bytes. its sha256 is `75646e04581c7bd16d0273d50e5d01b5d083aef2b4ea2655467a0c4895d385e4`.

## reproduce the build

in the repository, run `make self` from the root on an arm64 mac. the seed packs the sources and runs the port adapter. each native compiler packs the sources again and emits its successor. the check compares both generations with the independent seed image, signs each executable and runs orbit. from the extracted package, follow [the rebuild instructions](readme.md#rebuild-the-compiler).

the [digests](evidence/build/images.log) show the first build with the parent emitter, three identical builds with the new emitter and the independently generated image.

## independent origin

the pinned glean 0.14.0 at `effe42f` ran [the reversible adapter](bootstrap/emit.glean) with the 31 core files. the adapter transports the packed source and image in 32,768 planes of 256 bytes apiece in each direction. the return half reproduces the planes in reverse order. only the independent adapter uses that fixed transport. the [seed run](evidence/build/pinned.log) returned after 115,872 instructions and produced exactly the same unsigned image.

all compiler and certificate code is glean. the build uses the system loader and local signing tools. the lean models, the source audit and the independent test harnesses serve as separate checks. [the verification record](evidence/readme.md) links the tests to their results.
