# laws

a law says how a world changes from one date to the next. in softspace the way back is as much a part of a law as the way out. in c you write both, and nothing but care keeps them the same. in glean you write the way out. the way back is the same text read from its end, and the compiler holds the proof that it returns.

## the file

a program is a `.glean` file. it holds library declarations, worlds, laws, parts and journeys. it has no header and no main: `glean` reads it as it stands, with nothing beside it but glean. a step that is only done and undone inside a law is a part, and a journey is the laws of the file done one after another. `glean FILE.glean` checks a file, `glean --run FILE.glean` goes on its journeys, and what `glean --law FILE.glean` prints is every law of the file in the order they are written.

a program may also be a folder. what stands in it is read in the order of the names as one text. a file whose name ends in `.glean` gives its text, a folder gives what stands in it the same way, and a name that begins with a full stop is passed over. what a file names is known in the files after it. `glean FOLDER` checks it, `glean --run FOLDER` goes on its journeys, and what the checker says of a place it says of the file the place is in.

what is wrong with a program is said once, where it stands, and in the words a program is written in. a refusal quotes the statement as it is written. a law of a refused world, a journey of a refused law and a law that does a refused part are not checked, and nothing more is said of them. a world or a part that was never written is said so by its name.

## a journey

```glean
journey rang {
  plucked()
  20000 times { passes() }
}
```

a journey is written forward, as a law is, and no way back is written for it. it does a law, `name(numbers)`, or a law's way back, `back name(numbers)`. it does the same things a number of times, `20000 times { … }`, or counted, `each k < 300000 { lay(k * 7) }`. a number it gives is worked out from numbers and counters alone, so whatever a journey moves is moved by a law. a `round { … }` has to leave everything where it found it. that is how a journey says that two roads come to one place, or that a law which looks for something wrong finds nothing.

`glean --run` goes on a journey with the machine inside glean. every world of the file is laid as its registers say, and every one begins as nothing. an instruction is a law, the way it is done and up to seven numbers. the instructions come in through one bank of pbit and one page of qbit, fifteen to the page's window: 4,096 bytes, whatever the journey. each is done on the worlds and on the nest, and after each the machine's own cursor steps. the cursor is a glean program too ([`src/machine.glean`](../src/machine.glean)). its root is what every world and the nest come to, its clock is how many instructions were done, and what it has seen is every root in its turn. then the journey is read from its end. every instruction is undone, last first, and the root, the clock, what was seen, the page, the bank, every world and the nest are nothing again. the machine says so in one line:

```
rang: 20001 instructions, seen 11f9c6f71a90d109, returned
```

the machine makes no way back of its own. it is handed each law with the way back the kernel made of it ([`src/machine.c`](../src/machine.c)), and it does a step as the printed c does it, number for number. `glean --whole FILE.glean` says all of a file as one program in c, journeys and all. that program goes on them the plain way and says the same line, so the two are held against each other: `glean --laws` builds it three ways for every program of a folder.

## the machine's own code

the machine does a law two ways. it walks the law step by step, as it was handed. where the processor is arm64 or x86-64 it also writes the law out as code for that processor, once, when the program is handed over, and enters that code for every instruction ([`src/code.h`](../src/code.h)). the code keeps the names of a law where the walk keeps them. it reads and changes the same places in the same order, asks the same numbers and stops in the same words, so every place holds after an instruction what the walk leaves there. the two are two realizations of one law, and the end of an instruction is where they are held to each other (de geometria computationis, 4.4 and 7).

`glean --run FILE.glean` enters the code wherever code can be written, and walks the laws elsewhere. `--walked` has them walked, and `--coded` refuses a run that would walk them. `glean --code FILE.glean` says the code: how many bytes each law is, out and back, where the code of each step begins, and where each address stands. an address is written at its full width and its place is kept. read with every address as nothing, the code is the same bytes wherever the system lays the machine, and the last line names them by their sha-256. a file named after the program keeps those bytes. `glean --said FILE.glean` prints the program as it is handed to the machine, and the machine needs nothing else of it.

`make code` goes on every program that has a journey both ways and holds the two to one line, word for word. it has the code said twice and holds the bytes to each other, and to the bytes that are kept for each processor in [`receipts/code.txt`](../receipts/code.txt): one instruction written another way is another line there. ten laws that stop have to stop both ways in the same words, and three that ask their fns as deep as a fn goes have to say one line ([`tools/code.c`](../tools/code.c)). the arm64 code of all nineteen programs is the same bytes on macos and on linux.

measured on an apple m6 with the machine alone, the least of five runs each way, taken in turn while other work ran on the machine:

| program | instructions | walked | as the machine's own code |
| :--- | ---: | ---: | ---: |
| [`ring`](../examples/ring.glean) | 200,020 | 22.45 s | 8.14 s |
| [`lives`](../examples/lives.glean) | 2,001 | 9.01 s | 4.57 s |
| [`far`](../examples/far.glean) | 3 | 8.88 s | 4.48 s |
| [`wave`](../examples/wave.glean) | 20,001 | 2.07 s | 0.83 s |
| [`fall`](../examples/fall.glean) | 601 | 1.05 s | 0.58 s |
| [`nest`](../examples/nest.glean) | 301,003 | 1.37 s | 1.30 s |

the instructions of nest are short. what they cost is the bank, the page and the nest, and the code leaves those as they are.

## the rules

the line a journey says is made of where the worlds stand after each instruction, and where they stand follows from rules that fit on a page. a name has a key. a laid place that holds something comes to one word, made of the key of its world, where it is laid and what it holds. the nest comes to one root. after an instruction the cursor takes where everything stands as its root, counts, and adds what it sees. the rules are stated in the internet-draft of glean, [draft-lmtlssss-glean](ietf/draft-lmtlssss-glean-05.txt), with nine journeys as its vectors. a crossing of touch is among the rules. the glass is brought in forty-eight bytes to an instruction, wherever it differs from what the register holds.

[`tools/rules.c`](../tools/rules.c) uses none of the machine. it lays [`one`](../examples/one.glean), [`cursor`](../examples/cursor.glean), [`heap`](../examples/heap.glean), [`shared`](../examples/shared.glean), [`far`](../examples/far.glean), [`asks`](../examples/asks.glean), [`stage`](../examples/stage.glean) and [`bridge`](../examples/bridge) by hand, does their laws in plain steps, and works their lines out from the rules. stage and bridge stand on the ports, so each is worked twice, with nothing on touch and with the glass the draft gives. the fns of asks are worked there another way than they are written: the measure by taking away, the power by squares and the sum by its two ends. `make rules` holds each of the ten lines to the line the machine says. the draft is kept here, under [`docs/ietf`](ietf/draft-lmtlssss-glean-05.txt), and `make rules` also takes every whole program out of it as it is written, a folder file by file, and has the machine say the lines the draft states.

## alone

whoever writes in glean needs glean and nothing else. `make alone` makes the whole of glean under `.build/glean` in real files and no links, moves it to another place, and has it check and run every program of the examples there with an empty environment: no path, no home, no lean and no c compiler to be found ([`tools/alone.c`](../tools/alone.c)).

## the stack

up, air, water, pbit and qbit are part of glean. the build reads their [local sources](../architecture-lock.json) and checks them with the same compiler that checks a program. each `use` line names a library. the compiler resolves the names once and links the laws that a journey calls. inside a local law, `do` expands a part or a law against the registers in that world.

```glean
use up
use air
use water
use pbit
use qbit
```

the [joined program](../law/library/joined.glean) puts all five on one path. [up](../library/up.glean) reads 5 and 7 and emits 12. the question uses [air](../library/air.glean) to keep 12 and clear the temporary value. [water](../library/water.glean) advances the date to 13. one Fibonacci step in [pbit](../stack/pbit/laws) gives 14. [qbit](../stack/qbit/laws) moves that value to the next coordinate. the journey checks the registers, takes the steps back and repeats with 5 and 8 at a second address.

`glean --library` lists the names. `glean --library qbit` prints the source. `glean --run @qbit` runs every journey in it. `glean --run @qbit gated` selects one. the GHZ preparation uses `ghz_vacuum` and pbit retains `vacuum`.

`make library` compares each of the 58 journeys and the joined program on the interpreter and the native code path. it checks the joined program against three builds of the emitted C. `make stack` then checks the local device contracts, including the qbit page, the pbit bank, light and touch. the locks keep the source history with the code. `make alone` moves the assembled compiler and runs the joined program in an empty environment.

## the ports

the machine has ports and no other way across its boundary. a register stands on a port, and where a journey names the port the register crosses.

```glean
world stage closed where
  registers
    light[y < 72, x < 128] : u32 on light
    glass[f < 16, k < 4]   : i32 on touch
    air[k < 800, c < 2]    : i16 on sound

journey played {
  each t < 48 { touch  leave()  sing(t)  light  sound  back sing(t) }
}
```

light goes out as liquidlight holds it, one word for each pixel, with red in its lowest ten bits, green in the next ten and blue in the ten above. sound goes out a band at a time, with one place of sixteen or thirty-two bits for each channel and 48,000 places to the second. touch comes in as the glass of softpoint, sixteen points of four words. the first two say where a point stands across and down in 1/256 of a pixel, the third is the name its device gave it, and the fourth is odd while the point is down. a register on touch written `name[s < dates, f < 16, k < 4]` holds several planes: the glass as it stands in the first, and as it stood one crossing before in each next.

where a journey says `light` or `sound`, the register is given to its device as it stands. where it says `touch`, the register is brought to the next plane of the device. what changes it is an instruction of the port, which carries forty-eight bytes of the plane wherever the two differ. it passes through the bank and the page like every other instruction, and the cursor steps for it. read from its end, the journey gives the same light and sound again and lays the plane before. a law reads what stands on touch and does not write it, so the way back finds there what the way out left, and the planes of the device say the rest. a journey that is touched returns as every journey does.

`glean --run FILE.glean --light FILM --sound TAPE --touch GLASS` says what stands for each device. the film takes every frame, the tape takes every band, and the glass holds one plane for each crossing. with nothing standing for a device, light and sound go nowhere and the glass gives nothing. `glean --whole` says the ports in c the plain way and takes the same three files. the whole request is read before a file is touched. a request that is refused leaves the film and the tape as they stood and makes neither, and where it is taken the glass is opened and measured before the machine opens what it writes. what it writes is opened as it stands, and made where it is not there, before any of it is emptied. a file that can not be opened leaves the other as it stood and takes away again the one that was made for the request, and one file is not given to two ports.

on linux the machine can be built to stand on the devices themselves. `--screen DEVICE` puts the light on a framebuffer of thirty-two bits a pixel, `--audio DEVICE` puts the sound on a playback device of the kernel, sixteen bits with a sign, two to a frame and 48,000 frames a second, and `--tablet DEVICE` takes touch from an input device that says where it is pressed. each asks the kernel itself and no library ([`linux-screen.inc`](../src/linux-screen.inc), [`linux-pcm.inc`](../src/linux-pcm.inc), [`linux-tablet.inc`](../src/linux-tablet.inc)), and each is built in by its own switch, `GLEAN_LINUX_SCREEN`, `GLEAN_LINUX_SOUND` and `GLEAN_LINUX_TABLET`. a port takes a file or a device and not both.

`make ports` goes on every program that stands on a port, by the machine and by three builds of the printed c, with one glass ([`tools/ports.c`](../tools/ports.c)). the two say one line and leave one film and one tape, and each of those reads the same from either end. for [`stage`](../examples/stage.glean) the film and the tape are worked out a third time, from the glass alone and by what its two laws say they do.

the settled lattice of liquidlight and the glass of softpoint stand on the same ports ([`settled`](../stack/liquidlight/laws/settled.glean), [`glass`](../stack/softpoint/laws/glass.glean)). they are carried here with the other laws of the stack and go through this gate. in its own repository each core is held to its law. the film the machine leaves on light is the lattice the core of liquidlight holds, frame for frame, and the machine goes on the journey of softpoint with the glass its core wrote.

## numbers

a register holds eight, sixteen, thirty-two or sixty-four bits, counted with a sign or without one (`i8` to `u64`), or it goes round in numbers of its own (`0 ..< 100`). read, it is a number of thirty-two bits where it holds no more and of sixty-four where it does, with its sign or without. a number written down is thirty-two bits with a sign where it fits them, sixty-four with a sign where it fits those, and sixty-four without one from 2^63 as far as 2^64 - 1. what a law or a fn is given is sixty-four bits with a sign, and so is what a fn is worth. a register of eight or sixteen bits is read as thirty-two bits with a sign, whichever way it counts. the name of an `each` takes the width of its bound. it is thirty-two bits with a sign where the bound is that, and sixty-four with a sign otherwise, so a law counts as far as its bound goes. [`far`](../examples/far.glean) lays places of the nest across 2^31 and counts 2^31 + 2 of them, on the machine and in three builds of the printed c.

when two numbers meet in `+ - * / % & | ^`, or are compared, both are first made the same: the wider of the two, and without a sign where either of that width is without one. a sum, a difference and a product go round in that width. a number moved by `<<` or `>>` keeps its own kind, a count past its width goes round the width, and `>>` brings the sign down with a number that has one. `&&`, `||`, `!` and the comparisons say 1 or 0. a number divided by nothing stops the machine, in words.

these are the rules the printed c follows, stated in glean. [`examples/kinds.glean`](../examples/kinds.glean) has every kind meet every other, fifty ways on 1,024 numbers each, and the machine and three builds of the printed c say the same line of it.

## nested worlds

`nested` gives a world the same boundary at every depth. the root selects the state. each split has two children. a law can act at any depth through the same cursor.

```glean
/- one root and the two children at a split. the world stays the same size at every depth. -/
world cursor nested where
  registers
    root[k < 1] : u64
    child[k < 2] : u64

law cross() of cursor {
  root[0] ^= child[1]
  child[0] <-> child[1]
}
```

the declaration closes the world. each register of the cursor has one index, a literal extent of 1 or 2 and a fixed machine type. all fields together must fit in 4,096 bytes. the [kernel theorem](../src/glean/step.lean) is `glean.cursor_bound`. the compiler checks the declaration and the emitted c checks its layout again. `glean --seal examples/cursor.glean` reports `nested`, `closed` and `cursor_bytes`. this cursor occupies 32 bytes.

a scalar carries a root, a position or a value. a pair carries the children of a split. keep the descendants in the inner representation. [the rejected declarations](../examples/refused_worlds.glean) show how the compiler diagnoses an amplitude vector, a matrix, a variable extent or a reference outside the world. `make laws` checks the examples in both directions.

the cursor is what is measured here. the program that owns the branches accounts for the branches, the arithmetic and the requested output. the [qbit circuit](../stack/qbit/nested/circuit.glean) uses the [nested runtime](../src/glean/nest.h) from declaration to return.

### the nest

a register written with one address and no extent is of the nest. it has a place at every address of sixty-four bits. the cursor reaches it and does not hold it, so the world stays the size of its cursor however far its nest goes.

```lean
world heap nested where
  registers
    count[k < 1] : u64
    sum[k < 1] : i64
    x[v] : i64
    far[v] : i32

law lay(value) of heap {
  x[count[0]] += value
  count[0] += 1
}

law shift(step) of heap {
  each v < count[0] { x[v] += step }
  each v < count[0] { sum[0] += x[v] }
}
```

a law reads and changes a register of the nest as it does any other, and `returns` stands for it as it does for any other: the kernel's world already has a place at every index. where a place is, is a number like any other, so a law can follow one register into another. `glean.cursor_bound` counts the cursor alone, and `glean --seal` lists the registers of the nest under `nest`.

a register of the nest is known by its name. worlds that reach the same nest and write a register of the same name reach the same register, so a world writes only the registers its own laws are about. it is kept one way in every world that reaches it.

a closed world that is laid reaches the nest as a cursor does. it writes the register with one address and no extent beside the registers it lays. that is how a world that stands on the ports and a nested program hand each other what they hold. [`bridge`](../examples/bridge) is a folder of three files, with a deck on the three ports, a mind in a cursor of eight bytes, and a journey in which the glass goes from the deck through the nest to the mind, what the mind makes of it comes back to the light and the air, and the nest is left empty.

glean prints two calls where a law reaches the nest, and [nest.h](../src/glean/nest.h) says them. it lays the nest as qbit lays any state: a pair of halves at every depth. a half that is nothing is kept nowhere, and equal halves are kept once. `glean_nest_settle` says the root, the same number for the same nest whatever was done to reach it.

[`examples/nest.glean`](../examples/nest.glean) measures it: a cursor of 16 bytes reaches 300,000 places and one a million million addresses away. out and back the cursor is its first 16 bytes, the root is 0 and no half is kept.

## a quantum program

[`examples/quantum.glean`](../examples/quantum.glean) is a quantum program written in glean, and nothing in the compiler or in the machine is about it. its state is every address that has an amplitude. an amplitude is four whole numbers, a + b w + c w^2 + d w^3 with w the eighth root of one, over the root of a whole number that the whole state shares, its weight. an address is the set of the sites that stand at one. a site is a number of as many bits as the journey says with `spans`, so the width of the state is not a number of the machine: the journeys below stand on sites past 2^64 and past 2^100, and the tool beside them on sites of 256 bits. a set is kept as qbit keeps a state, a pair of halves at every bit of the site, a half that is nothing kept nowhere and equal halves kept once, and the pairs are places of the nest.

a gate is a table of amplitudes that the journey gives entry by entry with `given`, on as many sites as `shaped` says, up to eight. with its adjoint a gate makes a whole number on every row, and `shaped` says that number too. it is 2 for a split, 1 for a turn or a crossing, and 25 for the rows 3/5, -4/5 and 4/5, 3/5, which are given as 3, -4, 4 and 3. `sound` writes nothing while the table and its adjoint make that number on every row and nothing between two rows, which is the table being unitary over the root of the number. `acts` does the gate on the sites that stand under it. every address that has an amplitude gets the addresses the gate can carry it to. the new amplitudes are worked out beside the old ones, the two change places, and the old ones are taken off again by the adjoint, which is the same table read the other way with every w turned. interference is a sum that comes to nothing there, in whole numbers, and the weight is the gate's number of times what it was. the way back of `acts` is made by the kernel as every way back is, and it is the adjoint gate with the addresses it made taken away again. `holds` and `weighs` write nothing while an address has the amplitude or the likelihood the journey says, `whole` writes nothing while all the likelihoods add up to the weight, `eases` takes the root of two out of every amplitude, and `lessens` takes out a whole number.

a gate keeps its whole name. give the name to `shaped` once, before the first `given`. the name picks a place in `place_of`, and the place, row, column and number pick a word of the table. the gates named 0 and 2^46 can stand side by side. place zero holds the two words that `eases` borrows, so the gate named 2^44 keeps its table through a division by the root of two.

take the tables back from the last one to the first. each live name has its own place from 1 to 2^46 − 1. the row and the column have eight bits each, the number has two, and the place has the other forty-six. [the proof](../proofs/lean/quantum_table_name.lean) gives the address of every word (`exact_word`), the distinct places of fresh names (`fresh`, `disjoint`), the words kept apart for division (`temporary`) and the directory after the last name goes back (`last_out`).

none of these numbers is a number of the machine. each of the four numbers of an amplitude, and the weight, is as many words of sixty-four bits as it needs, the least first, and the words are places of the nest. the four numbers of an amplitude squared and added are half of its likelihood and of the likelihood it has where w is read as its cube. a gate that is sound keeps both sums of likelihoods, so no number of an amplitude is past the root of the weight. the amplitudes are as long as the weight makes them, half its words and one, and they take a word when the weight takes its second. a gate works two words longer, which the products of one table cannot fill, and lets the two go again where they are the sign. a sum is made a word at a time. what each word carries to the next is kept beside it while the sum is made and is read off the sum again from the highest word down, so nothing is kept of the adding, and the same step from its end takes away. the old amplitudes are made the gate's number of times themselves where they stand. an odd number times a word is undone by its inverse among the words, so a number is read back off its product from the highest word down, and the same step from its end divides. `lessens` and `eases` are that division done a word longer than the number, where a quotient that is no whole number shows as a word that is no sign. what does not divide, what is longer than its weight lets it be, and a sum laid past its length are left where `clean` sees them, so a journey is exact or it is lost. the clock is as many words as it needs as well. it counts the gates and the layings, a word more where every word went round, and each run of addresses that a gate or a laying makes keeps the clock it was made at, so the count of addresses before a gate is read off the last run again. `dated` says how long a program has run already, word by word, and `timed` writes nothing while a word of the clock is what the journey says. every sum, product and shift of the program that goes round is said in the words that go round, `addl`, `subl`, `mull`, `shll` and `shrl`, so the printed c is the same number at every level of every compiler. the lean of these steps is [`quantum_words.lean`](../proofs/lean/quantum_words.lean). a sum gives its word back and what it carried is read off it (`sum_gives_back`, `carry_read_back`, `carry_of_four`). an odd word is undone by the word that makes one with it, and one step of that word doubles the bits it holds for (`inverse_undoes`, `newton_doubles`). a number with one more word of its sign is the number it was (`sign_word_keeps`), and a quotient that fits is whole (`fits_is_whole`). the product of two words by their halves is `word_product_exact` in [`quantum_product.lean`](../proofs/lean/quantum_product.lean).

the meaning of the commands a journey says is written apart from the program, in [`proofs/lean/model.lean`](../proofs/lean/model.lean). there an address is a list of natural numbers and an amplitude is four integers, and a gate sends every amplitude from its column to every row, where the program gathers every row from its columns. an amplitude that comes to nothing is kept nowhere there, so the way back of the rotation leaves the list it began with and no nought beside it (`unitary_sparse_returned`), and an entry given in two parts is the entry given once (`given_adds`, `unitary_split_entry`). `unitary_meant`, `unitary_returned`, `relative_meant`, `complex_meant`, `interference_meant` and `wide_meant` work cases out by the kernel of lean alone, and the numbers they prove are the numbers the journeys hold. `pattern_place` is of every address, every list of sites and every row, and it has the sites laid as a row says read back as that row.

past the cases stand theorems of every program, and the lock asks for each of them. a word is any count of steps of the cavity done in order. it is a step itself, its way back is its steps taken back from the last, and it stays in the cavity (`cavity_word_forward_backward`, `cavity_word_backward_forward`, `cavity_word_confined`). a word stopped anywhere and taken back as far as the stop leaves what its first part made (`cavity_word_resume`). [`quantum_boundary.lean`](../proofs/lean/quantum_boundary.lean) carries an answer out of it. the word is done, what is read is put into a holder whose width is said before the program is chosen, and the word is taken back. the cavity is then as it was and the holder has the answer (`observe_return_exact`, `word_observation`), and asked a second time the holder is as it was too (`observe_return_twice`). [`quantum_matrix.lean`](../proofs/lean/quantum_matrix.lean) reads a gate as a table over any count of rows. a gate is linear (`apply_add`, `apply_scalar`), it keeps the inner product of two states times its number (`checked_inner`), and a gate whose table makes its number with its adjoint is undone by the adjoint over that number, exactly (`checked_gate_exact_roundtrips`).

numbers past a machine word are laws by themselves as well in [`law/quantum`](../law/quantum), eight files of number laws with journeys of their own. the ninth file, [`question.glean`](../law/quantum/question.glean), gives the question on two signs. [`index.glean`](../law/quantum/index.glean) is a number of any length, limbs of sixty-four bits with the least first. `advances` adds one through as many limbs as the carry goes and makes a limb where every limb was full, and its way back takes one away and gives the last limb up. it keeps the length it began with and a count of the limbs that are not nought, and takes both away again from the limbs it leaves. [`coeff.glean`](../law/quantum/coeff.glean) keeps the four numbers of an amplitude as a sign and a length of limbs each. `conjugates` and `negates` turn them, and `sums_coefficients` and `subtracts_coefficients` say which of two is the greater, add or take away limb by limb, and leave the carries and the borrows as they found them. [`product.glean`](../law/quantum/product.glean) multiplies two numbers of any length with their signs, every limb with every limb, and takes each carry away again from the limbs it left before the next pair is met. [`division.glean`](../law/quantum/division.glean) divides a number of any length by a factor of at most 2^32 that it is handed, the greatest limb first, and says how long the quotient is and what is left over. [`restoring.glean`](../law/quantum/restoring.glean) does one step of a division by a number of any length: what is left is doubled, the next bit comes in under it, and the divisor is taken away where it goes. [`binary-division.glean`](../law/quantum/binary-division.glean) does the whole of that division a bit at a time from the top, and keeps the quotient and what is left. its `divides_signed_exact` takes a number with its sign and a divisor that goes into it with nothing left over, and refuses one that leaves anything. [`nest.glean`](../law/quantum/nest.glean) lays amplitudes at places as far apart as 2^63 and 2^64 - 1, and [`address-alias.glean`](../law/quantum/address-alias.glean) names an address of any count of limbs by the path of its limbs, an edge made at its first visit and given up at its last. `make quantum` goes on their journeys by the machine and by three builds of the printed c.

their own journeys are cases written by hand, and `make quantum` draws others ([`tools/limbs.c`](../tools/limbs.c)). for each of sixteen numbers a holder draws numbers of nought to five limbs, with full limbs, empty limbs and limbs at the top bit among them, so that carries and borrows run the whole length. it works every answer out in c on a plain row, limb by limb, and writes journeys that lay the numbers, ask the law, and say what every limb of the answer has to be and that nothing is left beside it. glean goes on them with its laws walked and with its laws done as the machine's own code, and every one returns: 416 answers from six files of laws, counts on and back, sums, differences, turnings, products and divisions, every limb as it was worked out the other way. in each file a journey with one limb put wrong by one is lost, walked and as code, in the same words.

the lean beside them is of every number. a number and its limbs go to each other and back, and one added is one taken away ([`quantum_index.lean`](../proofs/lean/quantum_index.lean): `decode_encode`, `encode_decode`, `carry_borrow`, `borrow_carry`). the count that `advances` keeps adds one to every number and is taken away after it ([`quantum_index_scan.lean`](../proofs/lean/quantum_index_scan.lean): `scan_refines_increment`, `clear_after_scan`), and the four rounds of 2^62 that a law counts in reach every limb below 2^64 once (`native_tiled_position`, `tile_origin_unique`). a sign and its limbs are a whole number and no two of them the same one ([`quantum_coeff.lean`](../proofs/lean/quantum_coeff.lean): `value_pack`, `pack_value`), the carry and the borrow of each limb are the sum and the difference (`carry_scan`, `borrow_scan`), and what the laws leave is the sum, its sign and its length with no nought above it ([`quantum_coeff_sum.lean`](../proofs/lean/quantum_coeff_sum.lean): `composed_result_exact`, `subtract_as_sum`). the order of the steps of that law taken back is the order the kernel gives, and the kernel's own theorem returns it (`generated_inverse_order`, `generated_inverse_returns`). the limbs of a product are the product, with its sign ([`quantum_product.lean`](../proofs/lean/quantum_product.lean): `schoolbook_exact`, `signed_product_exact`). a quotient by a factor and what is left make the number again ([`quantum_division.lean`](../proofs/lean/quantum_division.lean): `division_scan_exact`), and so do the quotient and the remainder of the division a bit at a time ([`quantum_binary_division.lean`](../proofs/lean/quantum_binary_division.lean): `restoring_step_exact`, `binary_division_exact`). where nothing is left the quotient is read with its sign, and nought has none ([`quantum_signed_division.lean`](../proofs/lean/quantum_signed_division.lean): `exact_quotient_read`, `exact_quotient_no_negative_zero`). a path of limbs names one address and no other ([`quantum_address_path.lean`](../proofs/lean/quantum_address_path.lean): `node_injective`), and a nest read at a place gives what was laid there, shared halves and all ([`quantum_nest.lean`](../proofs/lean/quantum_nest.lean): `exact_read`, `shared_read`, `edit_return`).

the file has nineteen journeys. `crossed` splits one site, the 2^70th, in a program whose clock is three gates short of 2^64 when it begins, so the count of its gates goes past a machine word while it runs. split once, both addresses hold one over the root of two. split twice, the branches meet, and one address holds nothing. `tied` ties site 3, site 2^64 and site 2^100 and turns the middle one an eighth. `turned` is given the fourier transform of eight addresses as sixty-four entries, w to the row times the column. from the address 5 it leaves all eight with one size and each with its own turn, done again all of it stands at 3, and done four times it is back at 5. `found` asks a gate that hides the number 5 once, between two splits of every site, and all of the state stands at the address whose first three sites say 5.

the eight others are cases of the common order, named as the order names them. `identity` has no site and no gate. `interference` is a split, an eighth turn and a split with a second site that follows, and the two addresses left are met with (2 + root two) over 4 and (2 - root two) over 4. `phase` is a split, a half turn and a split, and all of the state stands at one. `unitary` is the gate 3/5, -4/5, 4/5, 3/5. from nought it leaves 3/5 and 4/5, its way back leaves one and nothing, and the gate followed by its adjoint, given as a gate of its own, leaves 25 and nothing over a weight of 625. `relative` does that turn only where another site stands at one, and from that site split it leaves 1, 0, 3/5 and 4/5 over the root of two. `complex` turns by (3 + 4i)/5 between two splits and leaves (4 + 2i)/5 and (1 - 2i)/5, met with 4/5 and 1/5. `entangled` is a split and a site that follows, with its way back, and `wide` is the same on a width of 2^64 + 3.

the next four go past a machine word, three in their numbers and one in its clock. `grown` does the turn by 3/5 and 4/5 forty times, and the two amplitudes are the two parts of (3 + 4i) to the fortieth, numbers of two words over the root of a weight of three. the journey says every word of them, the word past the last, which is the sign, every word of their likelihoods and every word of the weight, and its way back leaves one and nothing. `eased` splits one site a hundred and forty times, so that 2^70 stands at nought over a weight of 2^140, and eases a hundred and forty times down to one over a weight of one. `lessened` does the turn thirty times and its adjoint thirty times, which leaves 25 to the thirtieth over a weight of five words, and takes 25 out thirty times. `aged` begins two gates short of 2^128, so its clock is two full words and takes a third while one site is split four times, and the journey says each word of it.

the last three ask questions of the same state that `acts` changes. `reads_likelihood(k, c)` keeps the two signed numbers of the likelihood and its weight. `reading[0]` is the number of words of the weight. word h of the whole part, the part in the root of two and the weight stands at 4h + 1, 4h + 2 and 4h + 3. `reads_sign(k, c, j)` keeps the sign of coefficient j, from zero to three, in `polarity[0]`. both answers start empty. the compiler supplies the inverse of the part that brings each answer into reach.

in `chosen` a half turn changes the sign and leaves the likelihood at one half. after the gates have been taken back, `directs` reads the kept sign and sends 8 to the second channel. `irrational` keeps (2 − √2) over 4. `kept_words` keeps the likelihood over 25 to the fortieth through forty inverse gates. these questions read the stored description of a state.

```
crossed: 42 instructions, seen dca6aa32bd7827b6, returned
tied: 46 instructions, seen 090fe6c5604fa859, returned
turned: 125 instructions, seen d03286ae86d3b287, returned
found: 305 instructions, seen d3ed2537cba755f7, returned
identity: 6 instructions, seen 176e984a84648550, returned
interference: 32 instructions, seen 267792c0622e58c9, returned
phase: 21 instructions, seen eb8f1704a196dfdc, returned
unitary: 38 instructions, seen 87e0b9c21e4ff998, returned
relative: 29 instructions, seen 86689bf38cd0ba03, returned
complex: 29 instructions, seen e920009e0d6e5465, returned
entangled: 30 instructions, seen 595d0cd0f3436535, returned
wide: 25 instructions, seen 3c0a0dc1879a65ab, returned
grown: 118 instructions, seen f1d3ccb246861b8f, returned
eased: 312 instructions, seen c8e195895a6b54e8, returned
lessened: 123 instructions, seen a6cbf343b1b8cc90, returned
aged: 34 instructions, seen 666f903aa949fee7, returned
chosen: 41 instructions, seen bea05e8ba5daab49, returned
irrational: 33 instructions, seen bd1780aa2717cbb6, returned
kept_words: 101 instructions, seen d192825ec13994d9, returned
```

the cursor of the world is 160 bytes at every width and every length of number. the instructions come in through the same page of 4,096 bytes and the same bank of 237,600, and what grows with the sites, the addresses, the gates and the words of the numbers is the nest. `glean --code examples/quantum.glean` says the laws as code: `acts` is 109,088 bytes for x86-64 on the way out and 108,844 on the way back.

`make quantum` is the other side ([`tools/quantum.c`](../tools/quantum.c)). for each of sixteen numbers a holder draws a width of site from 6 bits to 256, two to five sites, a first state and two to fourteen gates. the first state is one address with an amplitude of size one, or a few addresses with numbers of one word or of two. each gate is three to twelve small steps on one, two or three sites, a split, a turn, a crossing, or a turn by a fraction such as 3/5 and 4/5, which the holder multiplies into one table of whole numbers. glean is handed the tables. the holder keeps a plain row of amplitudes, twelve words to a number, and does the small steps on it. it says the weight as the likelihoods of what it lays add up, and after every gate the journey it writes says every word of every number each address has to hold, the word past the last as well, every word of the weight, and every word of one likelihood, which the holder multiplies out. glean goes on those journeys with its laws walked and with its laws done as the machine's own code, and every one returns: 102 gates that glean had not seen, numbers of up to three words, every word as it was worked out the other way. a journey with one word put wrong by one is lost, walked and as code, in the same words. `make quantum NUMBERS="7 2026"` draws from other numbers.

## indexed worlds

```glean
world wave closed where
  registers
    height[i < 1024] : i32
    pace[i < 1024]   : i32

law plucked() of wave { height[512] += 1 << 20 }
law passes() of wave {
  each i < 1022 { pace[i + 1] += (height[i] - 2 * height[i + 1] + height[i + 2]) >> 2 }
  each i < 1024 { height[i] += pace[i] }
}
```

with the journey above, `glean --run wave.glean` takes it 20,000 dates out and back. `glean --law wave.glean` checks it and prints c: a type `wave` whose every byte is a register's, `passes` and `passes_back`. there is nothing else to write.

## why it can be done at all

two kinds of change have a way back whatever the machine does with its numbers. a register may be changed by what that register does not name: `v[i] += e` is undone by `v[i] -= e` as long as `e` does not read `v[i]`. and two registers may change places. every statement of the language is one of these, or a way of saying where, how often and when.

so a law that would lose something is a law that breaks a rule you can read off its text, and it is refused where it stands.

```
examples/refused.glean:16:27: error: this law would lose something
  w->v[0] = (int32_t)((uint32_t)w->v[0] + (uint32_t)((w->v[0] * 3)));  v is changed by what v names, and nothing could bring it back
```

one theorem, [`returns`](../src/glean/step.lean), stands for every law that is not refused. it does not ask what an expression is worth, only what it reads. it holds for the machine's own arithmetic, wherever a division rounds and wherever a product goes round.

## what may be said

| | |
| :--- | :--- |
| `a[i] += e` `a[i] -= e` `a[i] ^= e` `turn a[i]` | a change by what `a[i]` does not say. `turn` is a change of sign |
| `a[i] <-> b[j]` | the two change places |
| `trade a[i] by m, b[j] by n` | `a[i] mod m` and `b[j] mod n` change places |
| `each x < n { … }` `when c { … }` `let x = e` | how often, whether, and a name for the rest of the block |
| `with look(…) { … }` | with the tables a look makes |
| `once a[i] when c { … }` | the first time `c` holds, the stamp `a[i]` is struck and the block is done |
| `borrow a[3] { … }` | room that is empty before and empty afterwards |
| `question part_name { … }` `question part_name on a[3] { … }` | do a part, keep the reading and take the part back |
| `do law` `do law where a = b, b = a` | another law, or the same one said of other registers |
| `undo law` | the same from its end |

**registers** hold `i8` to `u64`, or the numbers `lo ..< hi`, and go round at the end of them. with sizes, `x[i < 4096, c < 3]`, glean lays out the memory. with `is "…"` a register stands where your own c keeps it.

**a look** is c. it reads what it is handed and makes tables, and it may be as large as a solver and as fast as you can write it. it changes no register. the law says what it hands over, and is refused if a part of the step that stands on a look changes what the look was handed: on the way back it would see another world.

**friction** is `trade`. `trade v by 8, heat by 7` takes an eighth of a pace. what it takes is the remainder, the remainder goes to the heat, and the heat gives one back. two whole numbers go in and two come out. nothing is rounded away, so what has slowed down speeds up again on the way back, by the same steps.

**a stamp** is for what happens once: a grain strikes, a flake breaks off. `met[i] : i32 struck at t from -1` says -1 until `once met[i] when c { … }` strikes it with the clock. on the way back the stamp says that this is the moment, and `c` is not asked again. a look that is handed a stamp its own part strikes sees it as it was before.

**a decision** that changes what it was made from is written down, used, and taken back by a second look from the other side. [smoke's ash](https://smoke.aquariuslab.org/) breaks from the rod this way:

```lean
borrow cut[1] {
  with breaks(t) { cut[0] += broken() }       -- where does it break? seen before
  when cut[0] { … }                           -- it breaks
  with broke_at(t) { cut[0] -= broken() }     -- where did it break? seen after
}
```

**a life.** friction makes heat, and heat takes room. a law that rubs for ever in one place would need a register without end. `undo` gives the room back: live it, keep what came of it, and undo the living.

```lean
law thrown(n) of lives {
  each i < 64 { v[i] += pace(i, n) }
  do flight                          -- 200 dates with friction in every one
  each i < 64 { far[i] += x[i] }     -- what came of it
  undo flight                        -- the heat goes back into the pace it came from
  each i < 64 { v[i] -= pace(i, n) }
}
```

2,000 throws and their way back run in the registers of one. the surf of [beach](https://beach.aquariuslab.org) breaks this way: every wave is lived once on the sand, and undone out at sea while the next one breaks.

## a closed world

a world may say that it is closed. then all of it is written here. its registers are laid by glean, in the order they are written and with nothing between them: a world that would hold a byte that is no register's is refused where it is declared. what is worked out from numbers alone is a `fn`. a law names what it is given.

```lean
world ring closed where
  registers
    th[i < 4096] : u32
    held[k < 16] : u32
    who[k < 16]  : i64
  fns
    rate(i) = (((i & 4294967295) * 40503 + ((i >> 32) & 4294967295) * 2531011 + 1013904223) & 4294967295) | 1
    rung(i, j) = j < 32 ? (rate(i) << j) & 4294967295 : 0

law turns(j) of ring { each i < 4096 { th[i] += rung(i, j) } }
law looks(j) of ring { each k < 16 { held[k] += rung(who[k], j) } }
```

a fn may ask itself, and fns may ask each other. in [`asks`](../examples/asks.glean) the greatest measure of two numbers asks itself of the smaller and of what is left, as euclid takes it away (elements vii.2). a power asks itself of the square and of half the count, a sum asks itself twenty thousand deep, and two fns that say whether a count is even ask each other. every asking has its own copy of what the fn is given, so those numbers stand while the fns it asks are given theirs. the askings of fns that ask themselves, open at one time in one law, go 2^20 deep and no deeper. one more stops the machine in words, walked or as its own code.

a closed world has no tables, no looks and no place in memory that somebody else laid, and a law of it calls nothing that glean did not print. the machine inside glean runs closed worlds, and a journey is of closed worlds. an open world is for a law that is carried into a program written in c: its tables and its looks are that program's. each of these is refused where it stands, in words: `examples/refused.glean` and `examples/refused_worlds.glean` keep one of each.

`glean --seal ring.glean` says what the world is made of: its registers and how they are laid, its fns, its laws, and a list of everything it takes from outside. it says them as a program writes them, with a type such as `u32`, a size as a number of places, the state as a number of bytes, and what a law is given as its names. for a closed world that list is empty, and there is no way of writing the world that makes it otherwise.

## the braid

three ordered places. the first two are left alone and each is used once on the third. what they say together is now on one place: it is read there, and the same steps taken backwards give the place back. any one of the three can be the one that is asked. this is theorem 1 of ternary braiding of ordered dimensions, and it is the one instruction a program is compiled to: a place takes what other places say, and they are left as they were.

a wire is a register that is `lent`. it is nothing before it is borrowed and nothing after, so it is laid where it is borrowed and is no part of the world. a `part` is a step under a name. it is of no world. it is done in the world of the law that does it and checked there, so one part serves every world that has the registers it names, as they stand or named again with `where`. [`shared`](../examples/shared.glean) does one part in a world of sixty-four bits and in a world of sixteen and thirty-two. a part that asks a look names the world of the look, as `part name of world`. a law borrows wires, does a part, reads, and undoes the part:

```lean
world braid closed where
  registers
    r[k < 4096] : u64
    s[k < 4096] : u64
    z[k < 4096] : u64
    said[k < 4096] : u64
    t[k] : u64 lent

law onto_z() of braid { each k < 4096 { z[k] ^= r[k]  z[k] ^= s[k] } }
part brings of braid { t[0] ^= r[k]  t[0] ^= s[k]  t[0] ^= z[k] }
law reads() of braid { each k < 4096 { borrow t[1] { do brings  said[k] ^= t[0]  undo brings } } }
```

`examples/braid.glean` braids 4,096 threads one of two ways. on every thread any one place holds thirty-two ones and any two places show each of their four pairs sixteen times, whichever way it was braided. brought to any one place, that place reads the way on all sixty-four strands, and the way back returns the bytes. read on a borrowed wire, the three places have not moved. a wire used while it is not borrowed, or past what was borrowed, is refused where it stands.

a borrowing written this way is strung: a braid, a reading that writes nothing the braid reads or writes and leaves the wire alone, and the braid's way back. glean sees that in the form of the step (`St.strung`), and one theorem says the wire is nothing again on every world that fits (`strung_nothing`). so a strung borrowing asks nothing of its run, out or back. a borrowing of any other form is asked. `examples/lent.glean` takes one reading both ways: the strung borrowings are asked nothing, and the 4,096 that give the wire back by a longer road are asked a number each time one is done or undone, 16,384 on its journey out and back, none of them wrong. the seal of a world says of each law how many borrowings it has and how many of them are strung.

numbers with thirty-two bits after the point have six words of their own, printed by glean: `mulq`, `divq`, `sqrtq`, `log2q`, `hypq` and `rootq`. a product and a quotient are worked out on twice the width, a root is the largest number whose square is not more, and a logarithm is found a bit at a time. the long side of a corner and the root of a product keep their squares whole on twice the width, so small numbers lose nothing. the machine is never asked to round. `make words` holds 4,096 of each against the same sums done on twice the width ([`tools/words.c`](../tools/words.c)), and `examples/exact.glean` reads all six on a wire.

numbers the way a machine holds them have their words too, thirty of them: `addf`, `subf`, `mulf`, `divf`, `remf`, `cmpf` and `fmaf` for a single, the same seven ending in `d` for a double, `sqrtd`, and ten that make one kind from another: `ftod`, `dtof`, `itof`, `ltof`, `itod`, `ltod`, `ftoi`, `ftol`, `dtoi` and `dtol`. a single is its thirty-two bits with the sign carried up and a double is its sixty-four. each word gives the one answer the standard names, and what is no number has one pattern, so any two machines say the same. a whole number of sixty-four bits has five, carried around at the ends: `addl`, `subl`, `mull`, `shll` and `shrl`. a program written for such a machine is brought to braids word for word. `examples/machine.glean` holds 53 answers written down beforehand.

## a question

write the part that brings a distinction into reach and the reading to keep. glean compiles the two together. the way back is the inverse of the part.

```glean
part interferes of fringes {
  hand[0] += amp[a] + amp[b]
  hand[1] += amp[a] - amp[b]
}
law asks(a, b) of fringes {
  question interferes { answer[0] ^= hand[1] * hand[1] > hand[0] * hand[0] }
}
law routes(word) of fringes { channel[answer[0]] += word }
```

in [`question.glean`](../law/quantum/question.glean) each amplitude is one or minus one. each square is one. to ask whether the signs differ, `interferes` brings the sum and the difference to an empty hand. equal signs put the greater square in the sum. opposite signs put it in the difference. the reading flips one bit for opposite signs. the hand is empty again before `routes` reads that bit.

`glean --run law/quantum/question.glean` takes all four pairs. the first channel receives 1 and 8, the second 2 and 4. the journey checks the amplitudes, the hand and the bit at each reading, then both totals. the cursor holds 48 bytes. the amplitudes stand in the nest.

where the part needs a lent wire, write `question brings on t[1] { said[k] ^= t[0] }` as in [`lent.glean`](../examples/lent.glean). glean borrows the wire for the question and gives it back. a nested world uses its own cursor.

`glean --seal` names the registers the part reads or writes and the wire under `kept`. the reading writes to separate registers under `answer`. the kernel checks the separation in the world of each law, with every renaming in place. for a fitting world and a sound run, [`Question.restores` and `Question.retains`](../src/glean/speak.lean) give the result. every register outside the answer stands as it did before the part. every answer register stands as the reading left it.

## one boundary, any depth, any date

three theorems in `src/glean/protocol.lean` stand for every law there will be, as `returns` does. they are built on qbit's own proof that any state is laid on nested coordinates and recovered exactly at every depth. that file is held here byte for byte at its commit, and the build refuses any other.

`nest`. worlds within worlds, 2^n of them at depth n, each at an address of n bits. a law run in every one of them is a gate on those coordinates, its way back is the inverse gate, and the coordinates return, at every depth.

`ladder`. where a date acts as a rotor, rung j is 2^j dates at once, and each rung is the rung below it taken twice. n dates crossed on the rungs are n dates walked, and they take one rung for every one n is written with. `rotor` is the first such law, proved outright: a register turned by the same amount at every date.

`sight`. what an observer keeps of a world is a quotient of it. where the quotient has a law of its own, n steps of the world and then the look is the look and then n steps of what he keeps. so what he keeps is moved, and nothing else has to be.

a law crosses a date with `rungs`, and its way back takes the same rungs from the top down:

```lean
law crosses(n) of ring { rungs j of n { do turns  do looks } }
```

the ring of `examples/ring.glean` is 16,608 bytes. it is at date 10^18 in 24 rungs, and back to the byte. walked at a million dates a second, that date is 31,688 years away. eight of the sixteen parcels its observer holds are far out on a ring of 2^63 addresses, and they are kept nowhere but in his registers.

what a law holds inside is never erased, so erasure is paid where something crosses the boundary and nowhere else, however deep the nest and however far the date. how fast a machine does the work is a measured quantity, and it is written down beside the proof, never added to it.

## the works beside it

nine works of J. "greebledMind" A. set out the geometry this language is written in. they say what a state is, what it costs to read and to change a representation of it, and what has to be kept so that a change can be taken back. harmonia computationis takes the letters of revertere harmonia as its reversible vocabulary, and it treats the bank of pbit and the boundary of softspace among its models. each construct of glean is a case of a result there, and the table sets them side by side. each result has a written proof in the work. what glean relies on for the way back is checked by lean, in [`src/glean/step.lean`](../src/glean/step.lean) and in revertere harmonia.

| in glean | the result | where it is proved |
|---|---|---|
| a statement changes one place by what other places say, and they are left as they were | a letter reads some places and applies to another a permutation that the reading selects. the same reading selects the inverse on the way back | harmonia computationis, books VII and XIV |
| the way back is the statements from the last to the first, each turned | the inverse of a word is its letters, each inverted, from the last to the first | harmonia computationis, book XIV |
| `when` and `each` read nothing their block writes | a branch is taken back by a test that identifies it, and a loop by a count that can be recovered | harmonia computationis, book XIV |
| statements on separate places are done in either order | letters with distinct targets, neither a control of the other, commute. where every two events that are not ordered commute, every order ends in the same state | harmonia computationis VII.1 and book XIV |
| a wire is nothing before it is borrowed and nothing after | a permutation of data and borrowed places, a reading that adds to a kept register, and the permutation taken back leave the reading and nothing else. clean places are restored when the word ends | harmonia computationis VIII.3 and book XIV, de consummatione VIII.1 |
| a journey is read from its end, and nothing of what was done is kept | where every command is public and every letter is a permutation, a state needs one name at every date. the count of names stays bounded exactly where the letters are permutations | harmonia computationis XIV.3 and XIV.4, de geometria computationis 3.1 and 3.2 |
| fifteen instructions at a time pass through one page and one bank, and both are nothing again | a run and its return stay within the largest state, the largest scratch, a bank that returns between visits, what is kept and the schedule. a universal law is served through one port of fixed width | harmonia computationis XII.6, XII.7 and XIV.1 |
| a nested world has a place at every address | one fixed reversible law, with its program and its input laid directly, computes every computable function, and its step is a bijection of every configuration | harmonia computationis VIII.5 and XI.5, de geometria computationis 8.1 |
| the machine and the printed c say one line, and so do a law walked and the same law as the machine's own code | two realizations of one law differ by a renaming of what they hold, and they are compared where both decode. an implementation is certified by trying every admitted input and command for its successor, its restoration and its inverse | de geometria computationis 4.4, 7 and 9.1, harmonia computationis XV.1 and XV.2 |
| what an observer keeps moves by a law of its own | a summary moves by a step of its own exactly where equal summaries stay equal after a step, and that step is a bijection where the step of the state is | geometria informationis I.3, de potentia et actu IV.1 and IV.2 |
| a closed world is laid with no byte that is no register's | a layout supports a reading exactly where states with one name give one answer, and the least width in bits is the logarithm of the count of states, rounded up | de potentia et actu II.1, de geometria computationis 4 |
| where the worlds stand is kept as the places change | a sum kept beside the places costs two changes for an update and one consultation for a reading, where reading it afresh costs every place | de geometria computationis 7 |

geometria informationis and architectura computationis count what has to cross a cut by each date, on chains, on trees and through a relay. a port is the cut of this machine, and the number of a crossing is its date.

de situ et motu, de consummatione and de dimidia parte count what a reading costs. where n bits are stored so that a change of one of them changes at most two stored places, some parity of them takes at least n/2 consultations, rounded up, for every n through 8. that the same holds for every n is the conjecture of the half part, and the limit of the least count over n lies above 0.2212059 and at most one half. de harmonia arithmetica sets apart what a family of cells detects from what it reads exactly.

## the graph

`glean --graph` reads a graph of what is to be built. a node says what it does, what it needs, which theorems it stands on, what it erases at the boundary, what is measured of it, and its gate. it has no place to say that it is done, and a graph that gives it one is refused. what has passed is worked out from the files as they stand, every time, and a node passes only when its gate passes and everything it needs has passed. glean's own graph is `graph.json`, printed as [graph.md](graph.md).

## what is left to the run

the theorem asks four things of the numbers: what two registers trade is counted in ones and fits, a stamp is struck by a moment it can hold and does not hold yet, what was borrowed is empty again where the borrowing is not strung, and a look sees afterwards what it saw before. what is left to a run after the strung borrowings is `St.left`, and `returns_left` says it is enough for every way back. where a law undoes another, a strike is undone only where there was a reason for it. the machine inside glean looks at every one of them and counts, and so does the printed c compiled with `-DGLEAN_TRUE`. smoke answers 17,312,400 of these questions in 1,200 dates out and back, and none of them wrongly.

## the phases

leanonme sets the order in which a kernel is made: model, proof, three native builds, retire, positive, witness. a program goes through all of them without a step you could forget, and the machine inside glean goes on its journeys before the native builds do. `glean --laws` runs them over a folder ([`tools/law.c`](../tools/law.c)).

| phase | in a program |
| :--- | :--- |
| model | the laws are the model. the c is printed from them |
| proof | `loses_nothing`, decided by the kernel, and `returns` |
| retire | no host is written in c and no way back is written by hand: a journey is written in glean |
| machine | its journeys, out and back on the page and the bank |
| native 1 to 3 | the same journeys by the c printed of the whole program, at `-O3`, at `-O0` and with `-DGLEAN_TRUE` |
| positive | the machine and the three builds on one line: as many instructions, the same roots seen, all of them returned |
| witness | the count of what the theorem asked and how much of it was wrong, the same from the machine as from the c |

## a program in one executable

on macos a checked program is packed into one executable ([`tools/package.c`](../tools/package.c)). `make packable` makes the machine an archive once. `glean --said` says a program as it was checked, and the packer has the linker of the system lay what was said in a section of the executable that nothing writes to, and sign the result.

```sh
make packable
.build/toolchain/bin/glean --said program.glean > program.said
.build/tools/package .build/packable.a program.said ./program
./program --coded
```

the executable carries the program and takes no file beside it. it goes on the journeys it is asked for, walked or as the machine's own code, and stands on the machine's ports as `glean --run` does. a section that is empty, that does not begin as a packed program begins, or that has a nought inside it is refused in words, and the packer writes to no name that is already there. the packer asks macOS for its linker. the hosted runners carry nineteen checked programs in one executable for each system.

## read a source and take it back

`glean --source --pack compiler` writes the source frames. each member has a path length, a relative path, a byte count and the bytes. each length takes eight bytes, least significant first. the stream starts with `GSF1` and ends with a zero path length.

`glean --source --frames 1` reads a byte at a time from stdin and writes `GSC1`. a mark follows each source byte. `glean --source --restore 4096` checks the marks and gives back the exact source frames. `glean --source compiler` reads the folder directly. the caller keeps the source. the reader uses a 4,096-byte transfer page and a temporary file for the product. the file grows with the product. the reader delivers it after the last frame. stderr gives the first diagnostic and the byte account.

run `make source-readback` to check the [reader](../compiler), its return and an interrupted transfer.

## the three hosts

on macOS run `make host-mac host-reader`. use `make host-linux` on Linux. `make host-windows WIN_CC=x86_64-w64-mingw32-clang` builds the Windows executable with llvm-mingw. the Linux cross build takes `make host-musl` with `MUSL_CC`, `MUSL_ROOT` and `LINUX_UAPI`. each build uses the [same source list](../tools/host-bundle.c). the checked frames and file register are in `.build/host-frames.inc` and `.build/host-sources.txt`.

take the [runner](../tools/hosted.c) to its system. from its own folder run `./runner --run matrix` and `./runner --devices devices`. on Windows use `.\runner.exe`. each command creates a fresh directory. keep the executable beside both directories. the device run samples the pointer once, presents the light and plays the stereo bands. Linux takes a held tablet press. set `GLEAN_SCREEN`, `GLEAN_AUDIO` and `GLEAN_TABLET` to select the framebuffer, playback PCM and absolute input device.

collect the three folders under `.build/hosted/{mac,windows,linux}`. `make hosted` asks the [reader](../tools/host-read.c) to compare the programs, the two ways of going on each journey, the changed contact and the refused request. the reader computes each frame and band from the contact it read. it checks the live run against the replay on its own host. the same input has to give the same result on all three.

## the machine with no system under it

`make metal` boots the machine on the arm64 virt board of qemu with no system under it ([`tools/metal.c`](../tools/metal.c), [`src/metal`](../src/metal)). each of nineteen stock programs is checked on the host, built with clang and lld into an image that begins at the board's first instruction, and booted. the board goes on the journeys and says each line over its serial port, and every line has to be the line the host said. two of the programs stand on ports: on the board the light goes to its framebuffer, the sound to its sound device, and touch comes from its tablet.

the lean beside it is of the room a board has for the page, the bank and the stack, and of every pixel, sample and contact the ports carry ([`metal_light.lean`](../proofs/lean/metal_light.lean), [`metal_sound.lean`](../proofs/lean/metal_sound.lean), [`metal_touch.lean`](../proofs/lean/metal_touch.lean) and seven more). `make metal` asks for clang, lld and qemu, and node g19 passes where they are. it passes with qemu 11 on arm64 macos and with qemu 8 on x86-64 linux. the board's compiler is the system's own clang where there is one, because the clang inside a lean toolchain comes without the headers a c compiler brings. the board is one that qemu makes, and two files of musl stand in `src/metal` for the remainder of a division of numbers with a point.
