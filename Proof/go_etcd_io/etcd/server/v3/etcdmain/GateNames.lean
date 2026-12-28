/-
The names of the features that the server's gate registers: `ArgLaws` bounds with them the map that `--feature-gates` sets.
They are `FlagsLine`'s `keysIn`, `gateNames` and `gateKnown_keys`, which the initializer of `flagsline` needs too (this module held a
copy of them, and a module importing both failed: mainarm, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.FlagsLine
