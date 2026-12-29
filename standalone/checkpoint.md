# native compiler · 29 december 2026

the compiler reads [52 glean source files](source). its packed input is 1,245,024 bytes. the unsigned image is 4,210,712 bytes. its `SHA-256` is `33ca522b5acb62f967d656e5e87e313f523226c6e16f487faf73d885cc1a2430`. the locally signed command is 4,219,216 bytes.

the [entry law](source/entry/main.glean) selects the command. the [driver](source/core/19-driver.glean) links the core and reads the twelve files for the seven libraries. the operating system loads the image through `dyld` and `libSystem`. the command has no undefined symbols. [rebuild instructions](readme.md#build-the-compiler) cover use of the distributed seed and of a separately built compiler.

## two paths to the same image

the [native build](native.mk) accepts the source frame on standard input. the [port adapter](bootstrap/emit.glean) instead calls the same `produce` part from an ordinary journey. the run used 32,768 input planes of 256 bytes. the first eight bytes carry the frame length. the remaining space holds the frame and zero padding.

the [port run](evidence/native-arm64/port.log) restored all 8,388,608 input bytes. each outgoing plane matched its partner in the reverse half. the image recovered from the first half matched the direct build before and after signing. that compiler rebuilt its own image and compiled and ran `orbit`. the two paths share the emitter.

## declaration checks

the [native checker](deductions/kernel) checks 10,718 jobs. these include all [912 project declarations](deductions/declarations.tsv), 916 earlier library names and [2,600 further dependencies](deductions/imports.tsv). every library theorem has a proof body. the [run record](evidence/native-arm64/declarations.log) covers the four ranges. the [source comparison](evidence/native-arm64/correspondence.md) covers the translation. the [refusal record](evidence/native-arm64/declaration-controls.log) covers changed proof terms, job references, witnesses and axioms. the [proof guide](proofs.md#foundations) describes the three logical schemes and the native inference rules.

## execution records

- [native verification](evidence/native-arm64/verify.log) · the complete graph ran with 501 proof journeys. it checked the compiler, all seven libraries, examples and quantum laws. the compiler and all program inputs outside the proof set stayed fixed for the next run.
- [companion journeys at `ecd2aeb`](evidence/native-arm64/proofs.log) · the expanded set of 824 journeys returned in declaration order in walked, coded and standalone execution. the [offline kit](evidence/native-arm64/kit.log) reproduced the compiler and replayed the same set.
- [induction](evidence/native-arm64/induction.log) and [polynomial](evidence/native-arm64/polynomials.log) checks · all three execution modes detected each of sixteen altered derivations and seven altered polynomial witnesses.
- [source change](evidence/native-arm64/restore.log) · changing the command branch and an air coefficient changed the version output and the joined journey. rebuilding the original source with the changed compiler restored the signed executable byte for byte and the joined journey returned.
- [editor](evidence/native-arm64/editor.log) · the worker and server returned identical replies. both reported 21 document versions and restored the prior state seven times. the session kept both branches across undo and redo.
- [second machine](evidence/native-arm64/m1.log) · the signed builds on `M1` and `M6` matched. the joined program and all 19 original quantum journeys returned on both.
- [source transport](evidence/native-arm64/frames.log) · a round trip through the framed representation restored the complete input.
- [source omissions](evidence/native-arm64/omissions.log) · each line gives the missing member or damaged frame, exit status and number of output bytes. each refusal returned 15 and emitted zero bytes.
- [command checks](evidence/native-arm64/commands.log) · the law and program descriptions agree. the three image outputs match. all six refusal paths retained an empty output.

[proof replay](proofs.md) and [declaration coverage](obligations.json) track the formal work separately from these execution checks. the [earlier binary records](evidence/readme.md) belong to the preceding release.
