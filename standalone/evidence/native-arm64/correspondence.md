# Native proof correspondence

The baseline is `71d959e`. The project declarations come from `9c99ad2`.
An independent reader decoded the Glean program and compared it with
the source capture. It checked variable binding, universes, projections,
local definitions, integers, strings, declarations and reduction rules.
It compared the types and bodies directly. The native Glean checker
performs proof inference separately.

## Earlier declarations

All 912 project declarations retained their source path, line and name.
All 1,901 earlier jobs retained their types and bodies. The reader matched
the earlier 783,645 expression nodes after relabeling symbols and families.

The previous inventory supplied 955 signatures for 916 library theorems.
Each of those signatures now has a proof job. The reader also located
all 1,247 general cases. Each level parameter ranges over zero and an
arbitrary positive level. The two lists share 875 cases. Other proofs
use the same theorem names in 109 more specializations. Together these
sets give 1,436 distinct jobs for the original 916 names.
The [import index](../../deductions/imports.tsv) maps each name to its jobs.

## Complete native inventory

| Item | Count |
| --- | ---: |
| Project source jobs | 941 |
| Supporting project theorem jobs | 960 |
| Jobs for the 916 earlier library theorems | 1,436 |
| Additional library theorem names | 2,600 |
| Jobs for those additional names | 3,097 |
| Supporting definition jobs | 4,272 |
| Opaque interface witnesses | 12 |
| Total type and body pairs | 10,718 |
| Library theorems accepted by signature alone | 0 |
| Symbol types | 12,429 |
| Recursor equations | 606 |
| Expression nodes | 1,444,654 |
| Declaration and rule rows | 62,808 |

All native expressions and symbols are reachable. The reader traced
158,405 dependencies between jobs. Each leads to an earlier
job. A second traversal followed definitions to connect theorems with
their prior theorem dependencies. It found 101,158 such pairs.

The source capture contains 1,591,759 expression nodes. The reader matched
1,294,022 directly. The other 297,737 occur in unused constructor
dependencies. The reader also decoded twelve native witnesses for opaque
interfaces. These terms establish that each type has an inhabitant. The
checker keeps those terms opaque during conversion. Every source
node is accounted for. The comparison relies on the source capture,
the translation and the [documented foundations](../../proofs.md).
