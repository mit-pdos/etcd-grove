/-
The initialization of `github_com.imdea_software.swiftpaxos.examples.swiftnet` (hand-written, not
generated: etc/gen-init.py's swiftpaxos entry of `PLAIN_PARTS` leaves the driver out, its first run
handing the machine owned resources). Its package fact (`Base.lean`), which the program's generated
`PkgTable.lean` imports through this module; the machine's first-run boot is `BootLinked.lean`.
(Until 2026-12-01 one such module per command, `cmd/<n>/Init.lean`.)
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.Base
