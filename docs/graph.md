# glean: the language of softspace

a law is written once and forward. its way back is made from it. a closed world holds nothing that was written anywhere else. worlds nest to any depth, a date is crossed on its rungs, and an observer moves only what he keeps. each of these is a theorem, and each line below is worked out from the files as they stand.

13 of 20 pass. printed by `tools/graph.c` from `graph.json` (f6a70ee0e6ef), answers a8a4be6d1706. no line of it is written by hand.

## what it stands on

| name | what it says |
|---|---|
| glean.returns | every law that loses nothing comes back to the bytes it left, on every world that fits it (src/glean/step.lean) |
| glean.strung | a borrowing that is a braid, a reading and the braid's way back gives back what it was lent as nothing, by its form and on every world that fits it, and what is left to a run is enough for every way back (strung_nothing, left_sound, returns_left, src/glean/step.lean) |
| qbit.coordinates | any state is laid on nested coordinates and recovered exactly at every depth: join_split, split_join, evolve, rewind, matrix_recovery (qbit, proofs/lean/state.lean) |
| glean.nest | a law run in every world of a nest is a gate on qbit's coordinates, and its way back is the inverse gate, at every depth (src/glean/protocol.lean) |
| glean.ladder | n dates crossed on a ladder that lifts are n dates walked, in one rung for every one n is written with (ladder, ladder_rungs, ones_le) |
| glean.rotor | a register turned by the same amount at every date lifts, so it is at any date in those rungs, and comes back (rotor_crossed, rotor_back) |
| glean.sight | where what an observer keeps has a law of its own, n steps of the world and then the look is the look and then n steps of what he keeps (sight, sight_reads) |
| braid.reading | what the places say together is brought to any one of them, read there, and the same steps backwards return them as they were (ternary braiding of ordered dimensions, theorem 1, proved in lean: 10.5281/zenodo.25585728) |
| glean.cursor | a nested world is a cursor of scalars and pairs within 4,096 bytes, and every other register of it is of the nest: one address, reached and not held (src/glean/step.lean, cursor_bound) |

## kernel

2 of 2 pass.

| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |
|---|---|---|---|---|---|---|---|
| g1 | one theorem for every law: out and back is where it began |  | glean.returns | 0 bits inside a law |  | 5 of 5 theorems of src/glean/step.lean stand on allowed axioms | pass |
| g2 | qbit's arbitrary state, held here byte for byte at its commit |  | qbit.coordinates | 0 bits at every depth |  | 1 of 1 files are the ones pinned; 6 of 6 theorems of src/qbit/state.lean stand on allowed axioms | pass |

## protocol

1 of 1 pass.

| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |
|---|---|---|---|---|---|---|---|
| g3 | nest, ladder, rotor and sight, each proved once for every law there will be | g1, g2 | glean.nest, glean.ladder, glean.rotor, glean.sight | 0 bits, whatever the depth and the date |  | 7 of 7 theorems of src/glean/protocol.lean stand on allowed axioms | pass |

## language

8 of 8 pass.

| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |
|---|---|---|---|---|---|---|---|
| g4 | a closed world: registers, fns and laws, and nothing glean did not print | g3 | glean.returns | 0 bits; every byte is a register's |  | ring: closed, 3 registers, 3 laws, 1 crossings, 0 from outside, source 462ac61d9a35 | pass |
| g5 | a law that steps out of a closed world, and a world that is not what it says, are refused where they stand | g4 | glean.returns | nothing is printed for what is refused |  | 28 passes and 0 failures | pass |
| g6 | a ring crossed to date 10^18 and back, with parcels held that are kept nowhere | g4 | glean.ladder, glean.rotor, glean.sight | 0 bits; 16,576 bytes at every date | the digest at date 10^18 and the rungs taken, on three builds | ring: 16576 bytes, date 10^18 in 24 rungs 7634eab1293c47ca, returned, one digest on three buildspass | pass |
| g7 | a wire is lent: nothing before it is borrowed and nothing after. a part is brought to it, read, and undone, and the places it read have not moved | g4 | glean.returns, glean.strung, braid.reading | 0 bits; what was borrowed is empty again by the form of the borrowing, and the run is asked nothing of it | the digest of the places with the answer read, on three builds | braid: 131072 bytes, 4096 threads braided two ways, one place or two tell nothing, any one place of three tells all, 828017d3aaa86583, returned, one digest on t | pass |
| g8 | numbers with thirty-two bits after the point: product, quotient, root, logarithm, the long side of a corner and the root of a product, printed by glean and never rounded by the machine | g7 | glean.returns | 0 bits | 4,096 of each against the same sums on twice the width, on three builds | exact: 262144 bytes, 4096 products, quotients, roots, logarithms and corners as they are on twice the width, 090a82ec8825c282, returned, one digest on three bui | pass |
| g9 | numbers the way a machine holds them: whole numbers carried around at the ends, and singles and doubles as their bits, with every word the one answer the standard names | g7 | glean.returns | 0 bits | 53 answers written down beforehand, on three builds | machine: 1081344 bytes, 53 answers written down beforehand, ac77e3484d1214e7, returned, one digest on three buildspass | pass |
| g10 | a borrowing that is a braid, a reading and the braid's way back is strung: what it was lent is nothing again by its form, and its run is asked nothing. a borrowing of any other form is asked, out and back | g7 | glean.returns, glean.strung | 0 bits | what a run is asked: nothing of 4,096 strung borrowings, and 8,192 numbers of 4,096 that go back by a longer road | 5 of 5 theorems of src/glean/step.lean stand on allowed axioms; lent: 8192 numbers were asked for and 0 of them were wrong                                  pass | pass |
| g11 | a nested world reaches a nest. a register written with one address and no extent has a place at every address. the cursor does not hold it, and a law reads and changes it as it does any other | g4 | glean.returns, glean.cursor, qbit.coordinates | 0 bits | a cursor of 16 bytes, 300,000 places and one a million million addresses away, out and back with zero halves kept, on three builds | 1 of 1 theorems of src/glean/step.lean stand on allowed axioms; nest: heap: a cursor of 16 bytes reached 300000 places of the nest, fa0ac3d7d7170f5b returned, one digest on three buildspass | pass |

## its own language

2 of 9 pass.

| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |
|---|---|---|---|---|---|---|---|
| g12 | a program is a glean file: worlds, laws and parts. it has no header and no main, and no line of lean | g4 | glean.returns | 0 bits |  | 0 files that have to be gone; (^\|\n)(import\|open\|def\|theorem\|example\|namespace\|end)\b is in 0 of 15 files | pass |
| g13 | the toolchain is the kernel that proves a law and the c that carries it: no file of python, javascript or shell stands beside them | g12 | glean.returns | 0 bits |  | 0 files that have to be gone | pass |
| g14 | a program is taken out and back on glean's own page and bank. its journey is written in glean, no host is written in c, and no world of it is open to c | g12 | glean.nest, glean.cursor | what crosses the page |  | 11 files that have to be gone: examples/braid.c, examples/cursor.c, examples/exact.c, examples/fall.c, examples/lent.c, examples/lives.c, examples/mach; (^\|\n)world \w+ where\b is in 3 of 10 files: examples/fall.glean, examples/lives.glean, examples/wave.glean; make -s machine did not say ^machine: [0-9]+ programs out and back on one page of 4096 bytes and one bank, each returned$ | open |
| g15 | whoever writes in glean installs glean and nothing else: a program is checked and run with no lean and no c compiler beside it | g14 | glean.returns | 0 bits |  | make -s alone did not say ^alone: [0-9]+ programs checked and run with nothing on the path but glean$ (needs g14) | open |
| g16 | process, retrieval, light, touch and language are one stack: qbit, pbit, liquidlight, softpoint and glean pin each other, and the laws of all five are glean files checked here | g12 | qbit.coordinates | 0 bits |  | make -s stack did not say ^stack: qbit [0-9a-f]{7}, pbit [0-9a-f]{7}, liquidlight [0-9a-f]{7}, softpoint [0-9a-f]{7} and glean [0-9a-f]{7} pin each other, [0-9] | open |
| g18 | the machine has ports and no other way across its boundary. light goes out through liquidlight to the framebuffer, touch comes in through softpoint from the input devices, and sound goes out as light does: glean writes to each directly | g14 | glean.sight | what crosses a port |  | make -s ports did not say ^ports: [0-9]+ programs shown, touched and heard through the ports of the machine, each returned$ (needs g14) | open |
| g19 | glean runs on bare metal: its own kernel boots with nothing under it but the hardware, and the ports are that hardware | g15, g18 | glean.cursor | what crosses a port |  | make -s metal did not say ^metal: glean booted with no system under it, [0-9]+ programs out and back, each returned$ (needs g15, g18) | open |
| g20 | the same glean is one executable on mac, on windows and on linux, and takes the direct path each gives to the screen, the input devices and sound | g15, g18 | glean.cursor | what crosses a port |  | make -s hosted did not say ^hosted: mac, windows and linux, [0-9]+ programs on each, the same digests on all three$ (needs g15, g18) | open |
| g17 | glean is written in glean | g15, g16, g18, g19, g20 | glean.returns | 0 bits |  | make -s self did not say ^self: glean built by glean from [0-9]+ glean files, the same bytes twice$ (needs g15, g16, g18, g19, g20) | open |
