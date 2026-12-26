# glean: the language of softspace

a law is written once and forward. its way back is made from it. a closed world holds nothing that was written anywhere else. worlds nest to any depth, a date is crossed on its rungs, and an observer moves only what he keeps. each of these is a theorem. a program is its worlds, its laws and its journeys, and the machine inside glean goes on them, out and back on one page and one bank. each line below is worked out from the files as they stand.

20 of 23 pass. printed by `tools/graph.c` from `graph.json` (1e85c0c247a4), answers 98abb1ef86c6. no line of it is written by hand.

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
| braid.reading | what the places say together is brought to any one of them, read there, and the same steps backwards return them as they were (ternary braiding of ordered dimensions, theorem 1, proved in lean: 10.5281/zenodo.25603513) |
| glean.cursor | a nested world is a cursor of scalars and pairs within 4,096 bytes, and every other register of it is of the nest: one address, reached and not held (src/glean/step.lean, cursor_bound) |
| harmonia.letters | a letter reads some places and applies to another a permutation that the reading selects, and a word is taken back by its letters, each inverted, from the last to the first (harmonia computationis, books VII and XIV, written proof: 10.5281/zenodo.25648308) |
| harmonia.borrowing | a permutation of data and borrowed places, a reading that adds to a kept register, and the permutation taken back leave the reading and nothing else, and clean places are restored when the word ends (harmonia computationis VIII.3 and book XIV, de consummatione VIII.1, written proofs: 10.5281/zenodo.25648308, 10.5281/zenodo.25648326) |
| harmonia.boundary | a run and its return stay within the largest state, the largest scratch, a bank that returns between visits, what is kept and the schedule, and where every command is public and every letter a permutation a state needs one name at every date (harmonia computationis XII.6, XII.7, XIV.1, XIV.3 and XIV.4, de geometria computationis 3.2, written proofs: 10.5281/zenodo.25648308, 10.5281/zenodo.25648337) |
| harmonia.universal | one fixed reversible law, with its program and its input laid directly, computes every computable function, and its step is a bijection of every configuration (harmonia computationis VIII.5 and XI.5, de geometria computationis 8.1, written proofs: 10.5281/zenodo.25648308, 10.5281/zenodo.25648337) |
| geometria.realization | two realizations of one law differ by a renaming of what they hold and are compared where both decode, and an implementation is certified by trying every admitted input and command for its successor, its restoration and its inverse (de geometria computationis 4.4 and 7, harmonia computationis XV.2, written proofs: 10.5281/zenodo.25648337, 10.5281/zenodo.25648308) |
| informatio.descent | a summary of a state moves by a step of its own exactly where equal summaries stay equal after a step, and that step is a bijection where the step of the state is (geometria informationis I.3, de potentia et actu IV.1 and IV.2, written proofs: 10.5281/zenodo.25648275, 10.5281/zenodo.25648310) |

## kernel

2 of 2 pass.

| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |
|---|---|---|---|---|---|---|---|
| g1 | one theorem for every law: out and back is where it began |  | glean.returns, harmonia.letters | 0 bits inside a law |  | 5 of 5 theorems of src/glean/step.lean stand on allowed axioms | pass |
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
| g4 | a closed world: registers, fns and laws, and nothing glean did not print | g3 | glean.returns | 0 bits; every byte is a register's |  | ring: closed, 4 registers, 5 laws, 1 crossings, 0 from outside, source 382dd8a4c15a | pass |
| g5 | a law that steps out of a closed world, and a world that is not what it says, are refused where they stand | g4 | glean.returns | nothing is printed for what is refused |  | 57 passes and 0 failures | pass |
| g6 | a ring crossed to date 10^18 and back, with parcels held that are kept nowhere | g4 | glean.ladder, glean.rotor, glean.sight | 0 bits; 16,608 bytes at every date | every root on the way to date 10^18 and back, seen by the machine and by the printed c on three builds | ring: walked: 200020 instructions, seen f5bf1d1587894a50, returned, the machine and the printed c on three builds pass | pass |
| g7 | a wire is lent: nothing before it is borrowed and nothing after. a part is brought to it, read, and undone, and the places it read have not moved | g4 | glean.returns, glean.strung, braid.reading, harmonia.borrowing | 0 bits; what was borrowed is empty again by the form of the borrowing, and the run is asked nothing of it | every root of 4,096 threads braided two ways and read, seen by the machine and by the printed c on three builds | braid: braided: 30 instructions, seen b06a8f628e0d2963, returned, the machine and the printed c on three builds pass | pass |
| g8 | numbers with thirty-two bits after the point: product, quotient, root, logarithm, the long side of a corner and the root of a product, printed by glean and never rounded by the machine | g7 | glean.returns | 0 bits | 4,096 of each against the same sums on twice the width, and all six read on a wire by the machine and by the printed c on three builds | words: 4096 products, quotients, roots, logarithms and corners as they are on twice the width; exact: read: 2 instructions, seen a95536b90008b3b5, returned, the machine and the printed c on three builds pass | pass |
| g9 | numbers the way a machine holds them: whole numbers carried around at the ends, and singles and doubles as their bits, with every word the one answer the standard names | g7 | glean.returns | 0 bits | 53 answers written down beforehand, each found by the machine and by the printed c on three builds | machine: read: 4 instructions, seen ba7e149d77a60646, returned, the machine and the printed c on three builds pass | pass |
| g10 | a borrowing that is a braid, a reading and the braid's way back is strung: what it was lent is nothing again by its form, and its run is asked nothing. a borrowing of any other form is asked, out and back | g7 | glean.returns, glean.strung, harmonia.borrowing | 0 bits | what a run is asked: nothing of the strung borrowings, and 16,384 numbers of 4,096 that go back by a longer road, out and back | 5 of 5 theorems of src/glean/step.lean stand on allowed axioms; lent: 16384 numbers were asked for and 0 of them were wrong, by the machine and by the printed c pass | pass |
| g11 | a nested world reaches a nest. a register written with one address and no extent has a place at every address. the cursor does not hold it, and a law reads and changes it as it does any other | g4 | glean.returns, glean.cursor, qbit.coordinates, harmonia.universal | 0 bits | a cursor of 16 bytes, 300,000 places and one a million million addresses away, out and back with zero halves kept, by the machine and by the printed c on three builds | 1 of 1 theorems of src/glean/step.lean stand on allowed axioms; nest: heaped: 301003 instructions, seen 546f4d2fde0c3229, returned, the machine and the printed c on three builds pass | pass |

## its own language

9 of 12 pass.

| node | what it does | needs | stands on | erased at the boundary | measured | gate says | |
|---|---|---|---|---|---|---|---|
| g12 | a program is a glean file: worlds, laws and parts. it has no header and no main, and no line of lean | g4 | glean.returns | 0 bits |  | 0 files that have to be gone; (^\|\n)(import\|open\|def\|theorem\|example\|namespace\|end)\b is in 0 of 26 files | pass |
| g13 | the toolchain is the kernel that proves a law and the c that carries it: no file of python, javascript or shell stands beside them | g12 | glean.returns | 0 bits |  | 0 files that have to be gone | pass |
| g14 | a program is taken out and back on glean's own page and bank, which are the page of qbit and the bank of pbit, held here byte for byte. its journey is written in glean, no host is written in c, and no world of it is open to c | g12 | glean.returns, glean.nest, glean.cursor, harmonia.boundary | what crosses the page: 4,096 bytes, whatever the journey | every program that has a journey, out and back, and the same line from the machine as from the printed c on three builds | 5 of 5 files are the ones pinned; 0 files that have to be gone; (^\|\n)world \w+ where\b is in 0 of 20 files; machine: 18 programs out and back on one page of 4096 bytes and one bank, each returned | pass |
| g21 | what a number is, is said by glean: a register is read as thirty-two bits or sixty-four, with its sign or without, two numbers that meet are made the wider and the unsigned of the two, and a number divided by nothing stops the machine | g14 | glean.returns | 0 bits | eight kinds of register and three that go round in numbers of their own, met fifty ways on 1,024 numbers, the same by the machine and by the printed c on three builds | kinds: met: 4 instructions, seen 7b5e15037cb3b3a9, returned, the machine and the printed c on three builds pass | pass |
| g23 | the line a journey says follows from rules that fit on a page: the key of a name, where a world stands, the root of the nest, the step of the cursor and what a crossing of touch lays. eight journeys worked by hand from those rules alone say the lines the machine says, two of them with a glass on touch as well | g14 | glean.returns, geometria.realization | 0 bits | one closed world, one nested cursor, one nest, a part done in two worlds, an each past 2^31, fns that ask themselves, a stage on the three ports and two worlds that reach one nest, each worked without the machine | rules: 8 journeys worked from the rules alone, each says the line the machine says | pass |
| g22 | a law is done as the machine's own code, written by glean for the processor it stands on, arm64 or x86-64, and the roots it sees are the roots seen when the law is walked. a law that stops, stops both ways in the same words, and the code is the same bytes wherever the machine is laid, with every address read as nothing | g14 | glean.returns, geometria.realization | 0 bits | how long every journey takes walked, and as the machine's own code. how many bytes of code each program is, and how many addresses stand in them | code: 18 programs out and back as the machine's own code, the roots seen are the roots walked | pass |
| g15 | whoever writes in glean installs glean and nothing else: a program is checked and run with no lean and no c compiler beside it | g14 | glean.returns | 0 bits | the whole of glean in real files and no links, moved to another place, and every program checked and run by it there with an empty environment | alone: 18 programs checked and run with nothing on the path but glean | pass |
| g16 | process, retrieval, light, touch and language are one stack: qbit, pbit, liquidlight, softpoint and glean pin each other, and the laws of all five are glean files checked here | g12 | qbit.coordinates | 0 bits | the laws of qbit, pbit, liquidlight and softpoint carried byte for byte beside the lock of each, every one checked and walked out and back by this glean | stack: qbit 7765656, pbit 41e3b4e, liquidlight 4493953, softpoint 485704e and glean eae84c6 pin each other, 10 glean files checked | pass |
| g18 | the machine has ports and no other way across its boundary. a register stands on a port, and where a journey names the port the register crosses: light goes out as liquidlight holds it, one word for each pixel, sound goes out a band at a time, and touch comes in as softpoint's glass, sixteen points of four words, laid by instructions that pass through the bank and the page like every other | g14 | glean.sight, informatio.descent | what crosses a port | each program by the machine and by three builds of the printed c with one glass: one line, one film and one tape, each the same read from either end | ports: 4 programs through the ports of the machine, 3 shown, 3 touched and 2 heard, each returned | pass |
| g19 | glean runs on bare metal: its own kernel boots with nothing under it but the hardware, and the ports are that hardware | g15, g18, g22 | glean.cursor | what crosses a port |  | make -s metal did not say ^metal: glean booted with no system under it, [0-9]+ programs out and back, each returned$ | open |
| g20 | the same glean is one executable on mac, on windows and on linux, and takes the direct path each gives to the screen, the input devices and sound | g15, g18, g22 | glean.cursor, geometria.realization | what crosses a port |  | make -s hosted did not say ^hosted: mac, windows and linux, [0-9]+ programs on each, the same digests on all three$ | open |
| g17 | glean is written in glean | g15, g16, g18, g19, g20, g23 | glean.returns | 0 bits |  | make -s self did not say ^self: glean built by glean from [0-9]+ glean files, the same bytes twice$ (needs g19, g20) | open |
