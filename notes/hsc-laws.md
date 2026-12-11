# hSC/hSCF: the laws this work takes, and where each is discharged

The coordinator's rule (d4-hSC, 2026-12-10): no `.law` lands without its discharge on the same branch. This is the one
running list of the laws the hSCF instance at a lent first start (`robust/HSCFLent.lean`) adds or takes as
hypotheses, so that the data side's instance (`d4-hsc-btfs`) can discharge them all in one place. Status: **proved**
(discharged, site given), **open** (a hypothesis, with what it waits for), **defect** (false or unsatisfiable as
stated). Paths are under `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/robust/`.

| Law | Statement (short) | Taken by | Discharge | Status |
|---|---|---|---|---|
| `dataCreateUpdF.law S` | `S.Pm X … ⊢ btfCreUpd X` | (not taken: the instance assumes `S.Pm = memberInvX`, `hPm`) | `dataCreateUpdF_holds` (`BtFCreateUpd.lean`), at `S.Pm = memberInvX` | proved |
| `compPmK.law S` | `memberInvR (compX C id N.c n.g n.γrl) … ⊢ S.Pm (compWalLife N.γwf n.γbn n.γpn n.g.γwt) …` | (not taken) | inline in `specCaseComp_lentFresh` (as `memberInvXs`, with compKCtx's `hslC`), from `hPm` and the P11a tie `n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn` (the same names at `compPK`, `compDiskF`'s) | proved |
| `hPm` | `S.Pm = memberInvXs` (pointwise; `memberInvX` with the snapshot location tie `Cm.γ.snapLoc id = some dc.γd`, `BtFDataDefs`; was `memberInvX`, unsatisfiable by an S whose snapshot step takes the map, lead (A) 2026-12-10) | `specCaseComp_lentFresh` | `btfDataC`'s `Pm := memberInvXs` (`BtFInst.lean`): `rfl` | proved (at `btfDataC`) |
| `btfSnapDirF.law L S RD Qs` | `dataHalfK dd ∗ S.Qk … i0 ∗ S.Fr … ⊢ |={⊤}=> snapDirOwn ∗ snapFreeAll ∗ ghostMapAuth dc.γd 1 ∅ ∗ RD ∗ Qs i0 h` (P17: the map row is interim, until P21 gives `specLent` the store's `snapHandle`; under route (A) the store's invariant holds the map, so this row is to be replaced, not discharged) | `specCaseComp_lentFresh` | the data side's instance (its `Qk`/`Fr` concrete) | open: awaits the S instance and P21 |
| `s0VacAgree.law` | the lent vacancy's arm is the slot's | (dropped) | replaced by P12: the slot's persistent arm mark `s0ArmMark` (`S0Witness.lean`), `s0ArmMark_agree` | proved (gone) |
| `NewServer.specLent` | `NewServer.wp_proofLent`'s statement | `specCaseComp_lentFresh` (tiers: a defs module) | `NewServer.wp_proofLent` (`NewServerLent.lean`), applied in the linking module | proved |
| `btfIcF.law L S cl clr` (P13) | `⊢ □ ∀ i0, bootIcLaw clr (bootP (openLimit cfg)) ((S.mf cfg dc cl g γt).at i0)` at the member's one client `cl` (was `BtFData.ok.hIc` at every client: false, D13) | `specCaseComp_lentFresh` (at `clr := C.γ.cl`), for `bootFirstS`'s new pre row | `btfIcF_of_client` (`HSCFLent.lean`): at `S.mf = btfMf`, from the client's law at its payload (`□ ∀ i, bootIcLaw clr P (.crash i cl.KBc cl.IC cl.Out g.γfic g.γfout g.γfo …)`, the row `BootRestartComp`'s pre takes) via `dataIcLaw` | open: the client's law at M5's `cl` (`srvKBF`/`srvICK`) is M5's, the same open source as the restart's row |
| P20's premise | `∀ D, bkPreImage D → cl.C.preCreate D` | `specCaseComp_lentFresh` (`hPCi`), for `bootFirstS`'s new pure premise | `btfPreCreate_of_eq` (`HSCFLent.lean`): `id` at M5's `cl.C.preCreate := bkPreImage` | proved (at M5's class) |
| P10's laws (`memberBuiltLK`/`srvStop.slot` tag-indexed) | `newServerF.law` from a lent start | — | the lead's P10 text | open: P10 pending E |
