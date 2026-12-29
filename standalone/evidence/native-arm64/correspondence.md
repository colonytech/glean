# native proof correspondence

the independent reader compared the native deduction program with the fully elaborated declarations captured from the source at `9c99ad2`. it read the program, symbol table, declaration index and job order directly. it decoded all expressions, including bound variables, universes, projections, local bindings, natural numbers and Unicode strings. it checked each level variable separately at zero and as an arbitrary positive level.

| item | matched |
| --- | ---: |
| original declaration sites | 912 |
| root instances | 941 |
| generated helper instances | 960 |
| ordered type and body pairs | 1,901 |
| specialized symbol types | 6,382 |
| project theorem bodies | 1,899 |
| project definition bodies | 1,246 |
| imported definition bodies | 1,303 |
| recursor equations | 347 |
| native expression nodes | 783,645 |
| declaration and rule rows | 21,118 |

all native nodes and symbols are reachable. the 2,798 proof dependencies lead to earlier jobs, including dependencies through transparent definitions. every project declaration in the source capture has a native counterpart.

the capture contains 798,408 distinct expression nodes. the reader matched 769,193 directly. another 28,549 occur in unused imported constructor dependencies and 666 occur in the library implementations of operations that use native arithmetic. every source node is accounted for.

this comparison checks the translation. the native verifier checks the deductions using the imported lemma signatures, definitions and reduction rules.
