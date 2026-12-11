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

## D14: `hOpen` has no `noFsync` premise (fixed by P14)

- **Statement:** `BtFData.ok.hOpen` gives `backend.newFileM … cfg.UnsafeNoFsync' … (S.mf …)` at every `cfg`.
- **Why it is false:** at `S.mf = btfMf = dataMd …`, the crash mode, `newFileM` opens with `⌜noFsync = false⌝`
  (`InvNew.lean`). `S.Fx` (`btfFx`) never mentions `cfg`.
- **Countermodel:** any `cfg` with `UnsafeNoFsync' = true`.
- **Fix (P14):** `hOpen` takes `cfg.UnsafeNoFsync' = false →`. `bootFirstS_holds` has it from `bootCfgOk`. etcd with
  `--unsafe-no-fsync` is outside theorem A.

## D15: `hOpen` at `D0 = ∅` needs `cl.KBc ∅ ∅`, which nothing provides (P15 (iii), approved, not yet applied)

- **Statement:** at the create case (`d.db = none`) and at an existing empty file, `newFileM`'s update must give the
  payload `dataKB g cl ∅ ∅`, which contains `cl.KBc ∅ ∅`. `hOpen` holds for every `cl : DataCl GF`.
- **Why it fails:** no `DataCl` law gives `KBc ∅ ∅`, and at `∅` the body's `dataFirstLife` keeps only the pure arm
  of `dataKBLeft`.
- **Countermodel:** `KBc := fun _ _ => False`. It satisfies every `DataCl` law, and `btfFx R … d` at
  `d.db = none` stays satisfiable.
- **Fix (P15 (iii), E #92 7608654309):** `bootFirstS`'s pre takes `cl.KBc ∅ ∅`, which it passes to `hOpen`.
- **Status (2026-12-10):** not applied. Its source does not exist yet:
  - S0 allocates no `γi` (`s0_names_alloc`); the only `γi` allocation is `SlotRealize.lean`'s old route.
  - `KBc ∅ ∅` is a resource, so it needs a compK `.fresh` row.
  - The lead's design helper is on M5's concrete `cl` at a first start.

## D16: `hOpen`'s other inputs at `mf = dataMdG` have no source (P15 (i), (ii), (iv), approved, not yet applied)

- **Statement:** `newFileM` at `dataMdG` also takes `token g.γfo`, `£3`, `savedPredOwn g.γfic`/`g.γfout`, and the
  client laws `kbStepI cl.KBc cl.IC` and `kbSyncI cl.KBc cl.Out`. Only `dataBootF`'s post makes them;
  `dataCodeF`, compK `.fresh` and `bootFirstS`'s pre carry none of them.
- **Countermodel (`kbStepI` at a generic `cl`):** `KBc Dl Dn := ⌜Dl = Dn⌝` and `IC := True`. `kbStepI` then
  demands `⌜Dl = Dn⌝ ==∗ ⌜(if S = Dn then Dl else Dn) = S⌝`, which is false at `Dl = Dn ≠ S`.
- **Fix (P15, E #92 7608654309):** the parts are:
  - (i): `bootFirstS` takes `kbStepI`/`kbSyncI` at `cl`;
  - (ii): `dataCodeF` carries the tokens and saved predicates (btfs's, in `DataRep`/`DataBootF`);
  - (iv): `hOpen` takes them as arguments.
- **Status (2026-12-10):** not applied.
  - `kbSyncI (srvKBF k) (srvOutK k)` is proved (`srvKBF_sync`).
  - `kbStepI` at `srvKBF` is proved only with `γi` shot (`srvKBF_step_img`). At a first start `γi` is unshot, and
    no first-start `kbStepI` at `srvKBF` exists.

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
