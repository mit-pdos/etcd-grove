# hSC/hSCF: spec bugs found while instantiating `BtFData`, with their countermodels

Bugs in this repository's own specs (not etcd's), found on #92 while building the data side's instance of
`BtFData` (`robust/BootFirstComp.lean`; paths below are under
`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/robust/`). Each entry: the false or unsatisfiable
statement, a countermodel, and the fix (its ledger entry in `notes/specs-only/ledger.md`, block "#92 hSCF texts").

## D13: `BtFData.ok.hIc` is false (fixed by P13)

- **Statement:** `hIc : ∀ cfg dc cl g γt (clr : Cluster), ⊢ □ ∀ i0, bootIcLaw clr (bootP (openLimit cfg))
  ((S.mf cfg dc cl g γt).at i0)`, from `8dfedd11bb` (M4 BtF). It is unconditional and holds at every client
  `cl : DataCl GF`.
- **Why it is false:** at the intended `mf := btfMf` (`dataMd g cl cl.IC cl.Out …`), `bootIcLaw` unfolds to
  `kbIcLaw … (dataKB g cl) cl.IC`, whose conclusion includes `□ cl.IC Dn S`. `DataCl.IC` is an arbitrary field
  (`DataRep.lean`).
- **Countermodel:** `cl.IC := fun _ _ => False` and `cl.KBc := fun _ _ => True`. The law's inputs are satisfiable,
  and it derives `False`.
- **Fix (P13):** the law leaves `BtFData.ok`. `bootFirstS`'s pre takes it at `γ.cl`, as `BootRestartComp`'s pre
  takes its open's. The caller discharges it at the member's one client (`btfIcF.law`, `btfIcF_of_client` in
  `HSCFLent.lean`), from the client's law at its payload (the restart's row form, through `dataIcLaw`).
- **Landed uses:** none took it as given. `bootFirstS_holds` used `hS.hIc`, and both it and
  `bootFirstS_holds_btf` take `BtFData.ok` as a hypothesis. No instance of `BtFData.ok` exists, and no linking
  module applies either theorem.

## D20: nothing relates the client's pre-birth class to `bkPreImage` (fixed by P20)

- **Statement:** `hOpen`'s first open, at the pre-image `S.D0 … d` (`hPre`: `bkPreImage`), needs the client's
  `cl.C.preCreate` of it. `bootFirstS` quantifies `cl : DataCl GF` with no premise on `cl.C.preCreate`.
- **Countermodel:** a `DataCl` with `C.preCreate := fun _ => False`, `KBnone := False`, `KBc Dl Dc := ⌜Dl = Dc⌝`
  and `idx := 0`. Every field law holds:
  - `KBord`: `0 ≤ 0`, and `Dl = Dc` gives liveness;
  - `KBpre`: `KBnone` is `False`;
  - `KBat`: from `Dl = Dc`.
  Yet `preCreate ∅` is false, so the open's step at `∅` is unprovable.
- **Fix (P20):** `bootFirstS` takes `∀ D, bkPreImage D → cl.C.preCreate D`. At M5's `cl.C.preCreate := bkPreImage`
  it is `id` (`btfPreCreate_of_eq`, `HSCFLent.lean`).
