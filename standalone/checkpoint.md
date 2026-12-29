# binary compiler · 29 december 2026

the source starts at `04cc04e`. the 53 files pack to 5,035,924 bytes. the unsigned `arm64-apple-darwin` image occupies 5,188,176 bytes. its `SHA-256` is `08659d8e4946059a2bb3eb319d8488d581b31324b1345548bb50549647297319`. the signed executable occupies 5,198,560 bytes. [rebuild it](readme.md#rebuild-the-compiler) with an empty environment. the second and third builds produced identical source frames, unsigned images and signed executables.

the [binary layout proofs](proof/frames.lean) cover the split into two 32-bit words, page rounding and the separation of relocated offsets. the [target table](source/binary/arm64.glean) contains machine instructions and linked data. the [driver](source/core/19-driver.glean) compiles the core from its statements. the translation kit documents the toolchain that produced the table.

the [command entry](source/entry/main.glean) selects the reader, law suite, program or self-build. mode zero calls the same image writer as the [port adapter](bootstrap/emit.glean). both use `produce` in the driver. the [dispatch proofs](proof/frames.lean) check the mode selection in the model.

## rebuild

in a source checkout, run `make self` on an arm64 mac. the [port adapter](bootstrap/emit.glean) carries the packed compiler through the independent seed. the seed and two successors must emit the same bytes. the [native rebuild](evidence/binary/bootstrap.log) shows the source count and transfer results. the [image record](evidence/binary/images.log) covers the bit representation and source round trip.

from the archive, follow [the self-build instructions](readme.md#rebuild-the-compiler). compare the unsigned image before signing. the [verification record](evidence/readme.md) links to the execution logs.
