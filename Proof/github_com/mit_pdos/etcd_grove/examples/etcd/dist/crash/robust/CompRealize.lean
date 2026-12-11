/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3 skeleton; branch `robust-scaffold-icomp/2026-12-09`, not for landing).** The member-disk
interface (`Facade.lean`, `NewServerFacade.lean`) realized over the components: `I_comp`, over the WAL store
(`robust/WalStore*.lean`, n4b), the data store (`robust/DataRep.lean`) and the member invariant (`MemberInv.lean`'s
`memberInvR`). Today's `I_slot` (`SlotRealize.lean`) is C3's evidence that the facade is realizable; `I_comp` is the
realization M3 moves theorem A' to. Definitions only: its laws are in `CompLaws.lean` (after `RestartComp.lean`, whose
`.image` arms they use; owners in `SCAFFOLD.md`, "I_comp").

* `disk γm L ds`, by the abstract state's case:
  - `.fresh`: the components at rest at a first-start state (`absOf … = .fresh`): the WAL's closed representation
    (`walRepC`, at the generation's WAL area), the data directory at rest for a fresh member (`dataIdle … false`) and its
    carry (`dataCarry … false`: the lifecycle's component half, the index floor, the images' data), the member's halves
    of the two lifecycles at a `phaseOk` phase (no pending birth at rest), and today's non-area rows of a first start
    (`compRestF`: `slotDiskF` less `wal.bootResLeftD0`, which the two components replace);
  - `.image w`: the components at rest at an image `absOf w.S … = .image w` (`walRepC`'s saved arm, `dataIdle … true`,
    `dataCarry … true`), the birth's persistent exports (`walSaved`, `dataBorn`), and today's non-area rows of an image
    (`compRestI`: `slotDiskI` less its file and snapshot-directory rows).
* `proto`: as `I_slot`'s (R1-slot (a)): raft's durable state at `init` / `w.S`, the vacancy, the snapshot map at
  `.fresh`, the registry at `γm` (`slotProto`, from the defs
  module `SlotDefs`, which `SlotRealize` also imports).
* `keep γm L`: the cluster's facts, the running generation's stores at their names `n : CompRN` (`isDataStore`,
  `walStore` over `walRepR n.a n.γk n.γhw`, P-C1: a restart's WAL representation at the generation's area, closed or open,
  with the lifecycle half `compWalLife`) with their crash tokens, the member invariant `memberInvR` (`compX`) with its
  crash token, and the run's keep slot `P.srvK` (raft's durability, the WAL area's keep, raft's arm crash token).
* `code γm L ds`: `slotCode`'s shape at the component handles: the two stores, and the data directory's custody over
  them (`CompP.dirC`: a new `SrvCustody` mode, M3/M4, a parameter until it exists), raft's log invariant, the request
  ids and the KV member, at request names agreeing with the cluster's.

Parameters (`CompP`): the client's data payload and certificates (`DataCl`), which WAL area is the member's at a
generation (`walA`), the custody `dirC` over the stores' names `CompRN`, and the run's keep slot `srvK`. Provisional points are listed in `SCAFFOLD.md`, "I_comp".

Defs tier: definitions only.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.SrvRowsFromImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR MemberDur DiskImage WalAbs DataAbs WalFresh DbFresh CoupleCtx phaseOk absOf
  WalMeta
  DataN DataCl DataG walRepC walRep walStore walStoreN walSaved dataFresh dataBorn dataBornCertsAt
  dataIdle dataCarry isDataStore freshTie)

/-! ## The components' names and the member's parameters -/

section params
variable [GooseExts] [GooseSemantics] [GooseInterp]

/-- **The components' names fixed for the member's life** (across generations): the data component's (`DataN`) and
the WAL's lifecycle (`walFresh`/`walSaved`). The stores' per-generation names (the WAL store's abstract state, the data
store's pins `DataG`, the crash tokens) are the boot's. -/
structure CompN where
  c : DataN
  γwf : GName
  /-- (hKBnone (C′), coordinator-E #84 7590316133) the data client's lineage: the index of the client family's payload
  and `wal.Create` witnesses (`DataClF.at`), allocated once at the member's first start (`DataClF.KBalloc`) and kept
  through every boot and crash; `wal.Discard` resets the witness inside it (`DataClF.KBreset`). -/
  γkb : GName

/-- **The stores' names of a generation** (P-C2, coordinator-approved 2026-12-09; was `RestartComp.lean`'s): the WAL
area `a`, the WAL store's abstract-state name `γw`, the restart store's pins `γk` and the handle's one-shot `γhw`
(`walStoreR_alloc`), code's restart phase `o` (M4-A's), the data store's generation names `g`, and (P-C2 rev. 2) the
run's keep slot's name `γs` (`CompP.srvK`); (walBornG, H7-walarm 2026-12-09) the generation's birth mark's name `γbn`
(allocated fresh at every boot: `walUnbornG`/`walBornG`, `WalStore.lean`; `N.γwf` is life-long and never carries a
per-run fact); ((P), 2026-12-09) the generation's pending mark's name `γpn` (`walNoPendG`/`walPendG`: the first
`Save`'s write in this generation). -/
structure CompRN (GF : BundledGFunctors) where
  a : WalA GF
  γw : GName
  γk : GName
  γhw : GName
  /-- (4(b), H1, coordinator-E #84 7594968835) the handle's second one-shot: catch-up's reopen
  (`bootstrap.go:812-817`, case (B)); unshot forever at a first start -/
  γhw2 : GName
  /-- (F12 T6) the store's named mark (`walBootF`) and the backend-removed flag (`walRmNot`/`walRmShot`) -/
  γnm : GName
  γds : GName
  o : Perennial.EtcdGrove.Robust.WalRPh
  g : DataG
  γs : GName
  γbn : GName
  γpn : GName
  /-- (finding 9 (a), coordinator-E #84 7583100036, 7584437000) the not-born raft state's receipt: a `Bool` ghost
  variable, whole and `false` in the slot's arms (ii), (iii) and (iii′) while the member invariant's `compX.unborn` holds
  `raftState init`; `newRaftNode` lends that state to raft's node (`rnDurK_alloc_fresh`) and sets the receipt `true`,
  one half in `compX.unborn` in place of the state, the other in arm (i)'s not-born form. -/
  γrl : GName
  /-- (#92 D28 (1) C1, E #92 7612904163) **The writer of the image the generation's payload reads** (the keep slot's
  `k.ρo`): at a first start the run's own names (`srvKeyF`), at a restart the image's writer (`compRestI`'s). -/
  ρo : ReqNames
  /-- (#92 D28 (1) C1/C3/C4, E #92 7612904163, 7612950559) **The run's floors**: the stored index's lower bounds `γq`
  and the persisted-index floor `γpf` (what the payload's commit certificate and sync output are written in), allocated
  with `n` (their authorities go to the member boot, `memBootR.law`/`memBootFK.law`). -/
  γq : GName
  γpf : GName
  /-- (#92 P15 option 2 + 3, E #92 7615977442) **The run's payload phase** (a mono-nat: 0 pre-image, 1 boot data after
  `wal.Create`'s shot, 2 born), allocated with `n` (its authority goes to the member boot, as `γq`/`γpf`'s). -/
  γph : GName

/-- (hKBnone (C′), coordinator-E #84 7589932522, 7589978449, 7590109487, 7590119775, 7590302125, 7590316133; ledger
"hKBnone") **The data client as a family over a lineage name `γ`**: `DataCl`'s fields, the payload `KBc` and the
`wal.Create` witness `KBnone` indexed by `γ` (`at γ` is the component's `DataCl`), with the witness's shot side `KBshot`
(what `Create`'s end leaves; carried by the member invariant's named unsaved arms), the owner's side `KBown` (code's, for
the next run's payload), the reset `KBreset` (`removeBackendDurably` then `wal.Discard`, etcd `bootstrap.go:93-96`: the
owner's half the removed backend's store keeps (`KBdrop`, `dataKBLeft`) and the shot side re-point the lineage to an
unshot witness; E #84 7590866513) and the allocation
`KBalloc` (a member's first start). Witness: `kbRunClF` (`KBnoneWitness.lean`). -/
structure DataClF (GF : BundledGFunctors) [AllG GF] where
  KBc : GName → backend.Data → backend.Data → IProp GF
  imgC : w64 → backend.Data → IProp GF
  idx : backend.Data → Nat
  hKBt : ∀ γ Dl Dc, Timeless (KBc γ Dl Dc)
  hImgT : ∀ i D, Timeless (imgC i D)
  KBat : ∀ γ (Dl Dc D : backend.Data), D = Dl ∨ D = Dc → KBc γ Dl Dc ⊢ KBc γ D D
  C : CoupleCtx
  IC : backend.Data → backend.Data → IProp GF
  Out : backend.Data → IProp GF
  KBord : ∀ γ Dl Dc, KBc γ Dl Dc ⊢ ⌜idx Dl ≤ idx Dc ∧ (Perennial.EtcdGrove.Robust.dbLive Dl →
    Perennial.EtcdGrove.Robust.dbLive Dc)⌝
  KBnone : GName → IProp GF
  KBpre : ∀ γ D, KBc γ D D ∗ KBnone γ ⊢ ⌜C.preCreate D⌝
  KBshot : GName → IProp GF
  KBown : GName → IProp GF
  hKOt : ∀ γ, Timeless (KBown γ)
  hKNt : ∀ γ, Timeless (KBnone γ)
  hKSt : ∀ γ, Timeless (KBshot γ)
  KBdrop : ∀ γ Dl Dc, KBc γ Dl Dc ⊢ KBown γ
  KBreset : ∀ γ, KBown γ ∗ KBshot γ ⊢ |==> (KBnone γ ∗ KBown γ)
  /-- (#92 P24′ re-scope, KBshoot; coordinator-E #92 7609354561) **`wal.Create`'s shot**: the witness becomes the shot
  side. Spent at `Create`'s end (wal.go:269, after `Fsync(pdir)`), where the member invariant's unsaved tie moves from
  its unnamed-window disjunct (`phaseOk C .none b ∗ KBn`) to `walCreated γhw ∗ KBs` (`btfCreShoot`). Go: the run's
  `wal.Create` happens once per attempt (bootstrap.go:871); a discard (:96) re-arms through `KBreset`. Witness:
  `kbRun_shoot`. -/
  KBshoot : ∀ γ, KBnone γ ⊢ |==> KBshot γ
  KBalloc : ⊢ |==> ∃ γ, KBnone γ ∗ KBown γ
  /-- (#92 D28 (1), E #92 7610301042, 7610760576) **The payload keyed by its run's certificate names** `c : Key` (at the
  member: `(k.γ, k.ρo, k.γq, k.γpf)`, the names a commit's certificate `ICk c` and a sync's output `Outk c` are written
  in; `γq`, `γpf` are fresh at each restart's allocation, `SrvRowsFromImage.lean:115-116`): `KBc γ ⊣⊢ ∃ c, KBk γ c`
  (`KBk_c`, `KBc_k`), so that an open's step law `kbStepI (KBk γ c) (ICk c)` is at one run's names. -/
  Key : Type 1
  KBk : GName → Key → backend.Data → backend.Data → IProp GF
  hKBkt : ∀ γ c Dl Dc, Timeless (KBk γ c Dl Dc)
  KBk_c : ∀ γ c Dl Dc, KBk γ c Dl Dc ⊢ KBc γ Dl Dc
  KBc_k : ∀ γ Dl Dc, KBc γ Dl Dc ⊢ ∃ c, KBk γ c Dl Dc
  /-- (#92 D28 (1) (k2b), E #92 7612653221) **The keyed payload read at either of its data** (`KBat` at the run's
  names): the generation client's `KBat` (`atK`). Witness: `kbRunK_at` (`srvKBF_at`). -/
  KBkat : ∀ γ c (Dl Dc D : backend.Data), D = Dl ∨ D = Dc → KBk γ c Dl Dc ⊢ KBk γ c D D
  /-- (#92 D28 (1) C2, E #92 7612904163) **The key of a generation's run** (a definition, not a law): from raft's names,
  the writer of the image the generation's payload reads (`CompRN.ρo`), and the run's two floors (`CompRN.γq`,
  `CompRN.γpf`) and (P15) its phase (`CompRN.γph`). At the member: `((γ.cl, γ.boot), ρo, γq, γpf, γph)` (the registry `reg` is not read by the payload, and a
  restart allocates it after its data store). -/
  keyOf : SrvRaft → ReqNames → GName → GName → GName → Key
  /-- (#92 D28 (1)) an open's commit certificate and sync output at the run's names `c` -/
  ICk : Key → backend.Data → backend.Data → IProp GF
  Outk : Key → backend.Data → IProp GF
  /-- (#92 S3, E OK 7615536705) **The image certificate** of data `D` at raft's names `γ` and the image's writer `ρ`
  (persistent; at the member `bkImgAny`), what a restart's re-key takes in place of the run's authorities. -/
  Img : SrvRaft → ReqNames → backend.Data → IProp GF
  hImgP : ∀ γ ρ D, Persistent (Img γ ρ D)
  /-- (#92 P15 option 2 + 3, E #92 7615977442) **A key's fresh authorities** (at the member: the phase and the floor at
  `0`, `kbPk`), allocated with the run's names and spent by the generation's first payload at the key (`KBrekeyN`,
  `KBfresh`). -/
  Pk : Key → IProp GF
  hPkt : ∀ c, Timeless (Pk c)
  /-- (#92 P15 Rk0 amendment, E #92 7616683280) **A key's fresh authorities and a payload at the key exclude each
  other** (at the member, the payload holds the key's phase authority: `kbRunK_excl`); what refutes the removal of a
  keyed payload on the branch that keeps the first open's `Rk0`. -/
  KBkexcl : ∀ γ c D, Pk c ∗ KBk γ c D D ⊢ False
  /-- (#92 D28 (1), KBrekey, E #92 7610760576) **Re-keying a carried payload at an open, before the first image**: with
  `wal.Create`'s witness unshot, the payload at `(D, D)` is re-keyed at any names `c` (at the member: the boot window's
  pre-image arm reads no certificate name). Witness: `kbRun_rekeyN`. -/
  KBrekeyN : ∀ γ c D, KBc γ D D ∗ KBnone γ ∗ Pk c ⊢ |==> (KBk γ c D D ∗ KBnone γ)
  /-- (#92 S3, E OK 7615536705; P15 option 2 + 3) **Re-keying a restart's carried payload at its first open**, at the
  run's key `keyOf γr ρ q p ph`, from the image certificate at `(γr, ρ)`, the stored index's lower bound at `q`, and the
  persisted-index floor's and the phase's authorities at `p` and `ph` at `0` (what the restart's boot allocates; the old
  run's authorities are not needed). Witness: `kbRun_rekeyF` (the payload is born at the new key). -/
  KBrekeyF : ∀ γ (γr : SrvRaft) (ρ : ReqNames) (q p ph : GName) D,
    KBc γ D D ∗ □ Img γr ρ D ∗ monoNatLbOwn q (idx D) ∗ monoNatAuthOwn p 1 0 ∗ monoNatAuthOwn ph 1 0 ⊢
      |==> KBk γ (keyOf γr ρ q p ph) D D
  /-- (#92 P15 KBsync, E #92 7615595371) **The keyed payload's resync after a durable commit** (`kbSyncI`, what every
  open's commit invariant keeps): at a run's names `c`, the payload at `(Dl, Dn)` becomes `(Dn, Dn)` with the run's sync
  output `Outk c Dn`. `bootFirstS` takes it at the generation's client (`atK`), for the first open (`BtFData.hOpen`).
  Witness: `kbRunK_sync` (`srvKBF_sync`). -/
  KBsync : ∀ γ c, ⊢ Perennial.EtcdGrove.backend.kbSyncI (KBk γ c) (Outk c)
  /-- (#92 P15 option 2 + 3, E #92 7615977442) **The payload at an empty backend** (the first open of a generation at no
  data: a first start's, after a removal and `wal.Discard`, or with no backend file): the owner's half and the key's
  fresh authorities. Witness: `kbRun_fresh`. -/
  KBfresh : ∀ γ c, KBown γ ∗ Pk c ⊢ |==> KBk γ c ∅ ∅
  /-- (#92 P15 option 2 + 3) **The keyed payload's commit step** (`kbStepI` at the key's certificate `ICk c`), what every
  open's commit invariant keeps; the birth (phase 1 → 2) happens inside it. Witness: `kbRunK_step`. -/
  KBstep : ∀ γ c, ⊢ Perennial.EtcdGrove.backend.kbStepI (KBk γ c) (ICk c)
  /-- (#92 P15 option 2 + 3, (b)) **A sync output bounds the payload's data**: the key's floor is at most both data's
  index, so the store's floor raised at a durable commit (`bSynced`'s `□ Out D`) stays below every datum a crash may
  leave. Witness: `kbRunK_out`. -/
  KBout : ∀ γ c Dl Dc D, KBk γ c Dl Dc ∗ Outk c D ⊢ ⌜idx D ≤ idx Dl ∧ idx D ≤ idx Dc⌝

/-- **The component's client at the lineage `γ`.** -/
abbrev DataClF.at {GF : BundledGFunctors} [AllG GF] (F : DataClF GF) (γ : GName) : DataCl GF where
  KBc := F.KBc γ
  imgC := F.imgC
  idx := F.idx
  hKBt := F.hKBt γ
  hImgT := F.hImgT
  KBat := F.KBat γ
  C := F.C
  IC := F.IC
  Out := F.Out
  KBc0 := F.KBc γ
  hKBc0t := F.hKBt γ
  KBc_0 := fun _ _ => .rfl
  KBord := F.KBord γ
  KBnone := F.KBnone γ
  KBpre0 := F.KBpre γ
  KBown := F.KBown γ
  hKOt := F.hKOt γ
  KBdrop0 := F.KBdrop γ
  hKNt := F.hKNt γ
  Rk0 := iprop(False)
  hRk0t := by infer_instance
  KBrekey0 := fun _ => by iintro ⟨-, -, H⟩; iexfalso; iexact H
  KBexcl := fun _ => by iintro ⟨H, -⟩; iexact H

/-- (#92 D28 (1) (k2b), E #92 7612653221) **The component's client of one generation, at the run's names `κ`**: `.at γ`
with the payload keyed (`KBc := KBk γ κ`) and the open's certificate and sync output at `κ` (`ICk κ`, `Outk κ`), so that
every open of the generation (the first, the restart's, the recovery's, the live installs) steps one payload at one
run's names; the carried payload `KBc0` stays the lineage's `KBc γ` (what a crash leaves and the next generation
re-keys at its opens, `KBrekeyN`/`KBrekeyF`). Order, pre-image and drop through `KBk_c`. -/
abbrev DataClF.atK {GF : BundledGFunctors} [AllG GF] (F : DataClF GF) (γ : GName) (κ : F.Key) : DataCl GF where
  KBc := F.KBk γ κ
  imgC := F.imgC
  idx := F.idx
  hKBt := F.hKBkt γ κ
  hImgT := F.hImgT
  KBat := F.KBkat γ κ
  KBc0 := F.KBc γ
  hKBc0t := F.hKBt γ
  KBc_0 := F.KBk_c γ κ
  C := F.C
  IC := F.ICk κ
  Out := F.Outk κ
  KBord := fun Dl Dc => (F.KBk_c γ κ Dl Dc).trans (F.KBord γ Dl Dc)
  KBnone := F.KBnone γ
  KBpre0 := F.KBpre γ
  KBown := F.KBown γ
  hKOt := F.hKOt γ
  KBdrop0 := F.KBdrop γ
  hKNt := F.hKNt γ
  Rk0 := F.Pk κ
  hRk0t := F.hPkt κ
  KBrekey0 := fun D => F.KBrekeyN γ κ D
  KBexcl := fun D => F.KBkexcl γ κ D

/-- (#92 F14, E OK 7618348864) **A run's fresh authorities give its key's `Pk`** (a law on the client family, the
lent first start's glue `specCaseComp_lentFresh` takes it): the persisted floor's and the phase's authorities at `0`
(what the boot allocates, `memBootFK.law`, and compK `.fresh` carries) are `Pk` at the run's key. At M5's client
(`kbRunClF`): `kbRunClF_PkOf` (`Pk := kbPk`, by definition). -/
abbrev DataClF.PkOf.law {GF : BundledGFunctors} [AllG GF] (F : DataClF GF) : Prop :=
  ∀ (γr : SrvRaft) (ρ : ReqNames) (q p ph : GName),
    monoNatAuthOwn (GF := GF) p 1 0 ∗ monoNatAuthOwn ph 1 0 ⊢ F.Pk (F.keyOf γr ρ q p ph)

/-- **The member's parameters of the components**: the data component's client (`cl`), the WAL area of a generation
(`walA`), the data directory's custody over the stores at their names `n` that `NewServer` takes (`dirC`, P-C2), and
(I_comp_crash, lead-approved 2026-12-09) **the run's keep slot** `srvK`: what the custody leaves for a crash of the
running generation. Raft's durability (`rnDurInvK` with its crash tokens) and the WAL area's keep (`walInv`) are
allocated inside `NewServer` (`newRaftNode`, `wal.Open`), after (2) fixed `keep`, so `keep` holds them through this
slot (at the name `n.γs`, with its token in `keep`), as `I_slot`'s `srvKeepInv` does; its crash law is `compSrvCrash.law` (`CompLaws.lean`), discharged by whoever
instantiates the custody (proving-2's `CompRN`/`compK`). -/
structure CompP (GF : BundledGFunctors) [AllG GF] where
  cl : DataClF GF
  walA : GooseLocalGS GF → WalA GF → Prop
  dirC : GooseLocalGS GF → CompN → CompRN GF → ReqNames → DirState → IProp GF
  srvK : GooseLocalGS GF → CompN → CompRN GF → IProp GF

end params

section split
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A first start's non-area rows** (`slotDiskF` less `wal.bootResLeftD0`, the areas' leftovers, which the two
components' rest replaces): the incarnation key's claims entry and key fact, the node's boot token, the wait token, the
store's fresh names, the certificate and revisions' maps, the prefix's token or invariant. -/
def compRestF (C : MemberCl) (id : w64) : IProp GF :=
  iprop(∃ (n : Nat) (x : GName) (γs : srvApi.KVSNames) (cok rev : GName), ⌜x = γs.slog⌝ ∗
    ((idPfxOf (W16 (uint.Z id)), n) ↪[C.cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt C.fs (idPfxOf (W16 (uint.Z id)), n) x ∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl) ∗
    idWaitTokAt C.wn (idPfxOf (W16 (uint.Z id)), n) ∗
    (srvApi.newServerStoreFreshA (GF := GF) γs ∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit)) ∗
    (idPfxTok C.gen (idPfxOf (W16 (uint.Z id))) ∨ idPfxInv C.gen (idPfxOf (W16 (uint.Z id)))))

/-- **An image's non-area rows** (`slotImgRest` less the files row `srvFilesCH` with `walDanglingValid`, and the
snapshot directory's rows `snapRowB2`/`snapDirKeep`/`snapDirPre` with the removal counter, which the two components'
rest replaces): the restart's facts, raft's log lower bound, the image's KV facts, the consistent index's pair, the
configuration's rows, the WAL's crash image against raft's durable state. Provisional (`SCAFFOLD.md`, "I_comp"):
`walDanglingValid` read the files row's history, so it moves to the WAL component's rest. -/
def compRestIAt (C : MemberCl) (id : w64) (γm : GName) (ρo : ReqNames) (σ : StorContents) (D : backend.Data)
    (S : RaftState) : IProp GF :=
  iprop(⌜memberNmOk C.γk ρo⌝ ∗ etcdstart.memberRestartFacts { C.γ with reg := γm } ρo id ∗
    ∃ (i : w64) (A : List EntryModel) (m : Membership),
      ⌜ρo.rd.raft.raft = { C.γ with reg := γm } ∧ ρo.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρo.rd.raft A ∗
      ⌜uint.Z i = uint.Z ρo.rd.raft.ai0 + A.length ∧
        (imageRestAt ρo.rd.kv C.γ.boot i (ρo.rd.raft.pre ++ A) D ∨
          (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
            imageRestAt ρo.rd.kv C.γ.boot i (ρo.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
        imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A)⌝ ∗
      (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u) ∗
      (⌜i = W64 0⌝ ∨ srvCIPair C.γ.cl i (metaTermOf D)) ∗
      confAt C.γ.cl (uint.nat i) m ∗ confRowW C.γ.cl i D m ∗
      -- (#92 S3 (2), E OK 7615536705) the stored raft-term key certified and the stored term `A`'s last: with the rows
      -- above, the image certificate `bkImgAny` (`compRestIAt_img`)
      rkCert C.γ.cl (metaRaftTermOf D) ∗ ⌜bkImage.bkTermRow A D⌝ ∗
      wal.crashImageR C.γ.cl S σ)

/-- (#92 S3 (3), E OK 7615536705) **`compRestIAt` at some writer `ρo`** (the restart's boot names its run's key at
it, `memBootR.law`'s `n.ρo`). -/
def compRestI (C : MemberCl) (id : w64) (γm : GName) (σ : StorContents) (D : backend.Data) (S : RaftState) :
    IProp GF :=
  iprop(∃ ρo : ReqNames, compRestIAt C id γm ρo σ D S)

/-- **An image's data rows** (`compRestI` less the WAL's crash image, decision (d), coordinator-approved 2026-12-09):
the rows about the backend's durable data `D` and the crashed generation's names `ρo`, at the registry `γm`. A crash
gets them from the data store's client payload (`compKBRows.law`, `CompLaws.lean`: `P.cl.KBc D D`, kept across the crash
by `dataCarry`), not from the member invariant (they are about the crash's outcome, not the birth's). -/
def compRestD (C : MemberCl) (id : w64) (γm : GName) (D : backend.Data) : IProp GF :=
  iprop(∃ ρo : ReqNames, ⌜memberNmOk C.γk ρo⌝ ∗ etcdstart.memberRestartFacts { C.γ with reg := γm } ρo id ∗
    ∃ (i : w64) (A : List EntryModel) (m : Membership),
      ⌜ρo.rd.raft.raft = { C.γ with reg := γm } ∧ ρo.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρo.rd.raft A ∗
      ⌜uint.Z i = uint.Z ρo.rd.raft.ai0 + A.length ∧
        (imageRestAt ρo.rd.kv C.γ.boot i (ρo.rd.raft.pre ++ A) D ∨
          (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
            imageRestAt ρo.rd.kv C.γ.boot i (ρo.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
        imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A)⌝ ∗
      (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u) ∗
      (⌜i = W64 0⌝ ∨ srvCIPair C.γ.cl i (metaTermOf D)) ∗
      confAt C.γ.cl (uint.nat i) m ∗ confRowW C.γ.cl i D m ∗
      -- (#92 S3 (2)) as `compRestIAt`'s
      rkCert C.γ.cl (metaRaftTermOf D) ∗ ⌜bkImage.bkTermRow A D⌝)

/-- **`compRestI` splits** into the data rows and the WAL's crash image against raft's durable state (which a crash
gets from `rnDurK_crash.law`'s post, decision (c)). -/
theorem compRestI_split (C : MemberCl) (id : w64) (γm : GName) (σ : StorContents) (D : backend.Data)
    (S : RaftState) :
    compRestI (GF := GF) C id γm σ D S ⊣⊢ compRestD (GF := GF) C id γm D ∗ wal.crashImageR (GF := GF) C.γ.cl S σ := by
  unfold compRestI compRestIAt compRestD
  constructor
  · iintro ⟨%ρo, %Hk, Hrf, %i, %A, %m, %Hr, Hlb, %Hi, Hmv, Hci, Hca, Hcw, Hrk, %Htr, Hw⟩
    isplitr [Hw]
    · iexists ρo
      isplitr; · ipureintro; exact Hk
      isplitl [Hrf]; · iexact Hrf
      iexists i, A, m
      isplitr; · ipureintro; exact Hr
      isplitl [Hlb]; · iexact Hlb
      isplitr; · ipureintro; exact Hi
      isplitl [Hmv]; · iexact Hmv
      isplitl [Hci]; · iexact Hci
      isplitl [Hca]; · iexact Hca
      isplitl [Hcw]; · iexact Hcw
      isplitl [Hrk]; · iexact Hrk
      ipureintro; exact Htr
    iexact Hw
  · iintro ⟨⟨%ρo, %Hk, Hrf, %i, %A, %m, %Hr, Hlb, %Hi, Hmv, Hci, Hca, Hcw, Hrk, %Htr⟩, Hw⟩
    iexists ρo
    isplitr; · ipureintro; exact Hk
    isplitl [Hrf]; · iexact Hrf
    iexists i, A, m
    isplitr; · ipureintro; exact Hr
    isplitl [Hlb]; · iexact Hlb
    isplitr; · ipureintro; exact Hi
    isplitl [Hmv]; · iexact Hmv
    isplitl [Hci]; · iexact Hci
    isplitl [Hca]; · iexact Hca
    isplitl [Hcw]; · iexact Hcw
    isplitl [Hrk]; · iexact Hrk
    isplitr; · ipureintro; exact Htr
    iexact Hw

/-- (#92 S3 (2), E OK 7615536705) **The image certificate from an image's rows**: `compRestIAt` at the writer `ρo`
gives `bkImgAny` at the member's raft names (at the registry `γm`) and `ρo`, persistently: the committed prefix's lower
bound, the rest and state facts, the mvcc image, the term row and the certified raft-term key, the configuration's
rows. -/
theorem compRestIAt_img (C : MemberCl) (id : w64) (γm : GName) (ρo : ReqNames) (σ : StorContents) (D : backend.Data)
    (S : RaftState) :
    compRestIAt (GF := GF) C id γm ρo σ D S ⊢ □ bkImage.bkImgAny { C.γ with reg := γm } ρo D := by
  unfold compRestIAt
  iintro ⟨-, -, %i, %A, %m, -, #Hlb, %Hi, #Hmv, -, #Hca, #Hcw, #Hrk, %Htr, -⟩
  imodintro
  unfold bkImage.bkImgAny bkImage.bkImg
  iexists i, A, m
  isplitr; · iexact Hlb
  isplitr; · ipureintro; exact ⟨Hi.1, Hi.2.1, Hi.2.2, Htr⟩
  isplitr; · iexact Hmv
  isplitr; · iexact Hrk
  isplitr; · iexact Hca
  iexact Hcw

/-- **The components' exports to the member invariant** (`CompExports`, coupling revision §§3.1-3.2): the WAL's
lifecycle (`walFresh`, `walSaved`), the data's (`dataFresh`, `dataBorn`), the born state's data-side certificates
(`dataBornCertsAt` at some snapshot index: provisional, the WAL side is to supply the index the first `Save`'s records
name), and raft's initial durable state for a member not born with its (empty) snapshot map (I_comp_crash: a
crash of a member not born gives `slotProtoF`'s map back from here): at rest the map's authority, whole and empty; while
the generation `g`'s snapshot directory holds it (from its `Mkdir` on, the directory's invariant), the receipt of the
directory's pin (`dataPin g.γps γk`, persistent), with which the body's crash gives the authority back
(`dataUnbornOut`, (a′) H7-d11 2026-12-09). (F12 T6, F2) The unsaved WAL's tie's vocabulary: the store's named mark
minted at the boot, the handle's one-shot shot (`Create` ended), the backend-removed flag. (Finding 9 (a),
coordinator-E #84 7583100036, 7584437000) **Raft's initial state is lendable**: `raftState init`, or, once `newRaftNode`
has moved it into raft's node (`rnDurK_alloc_fresh`, before the member is born: a first start's `bootstrap.go:647`
runs before raft's first `Save`, `raft.go:276`), the receipt's half `ghostVar γrl ½ true` (the slot's arm (i) holds the
other half; arms (ii), (iii), (iii′) hold the receipt whole and `false`, which refutes the lent form). -/
def compX (C : MemberCl) (id : w64) (c : DataN) (g : Perennial.EtcdGrove.Robust.DataG) (γrl : GName) :
    CompExports GF where
  walFresh γ q k := Perennial.EtcdGrove.Robust.walFresh γ q k
  walSaved γ md := walSaved γ md
  dataFresh γ q b := dataFresh γ q b
  dataBorn γ := dataBorn γ
  bornCerts _ _ := iprop(∃ j : w64, dataBornCertsAt c.γd c.γix j)
  unborn := iprop((raftState C.γ.cl id RaftState.init ∨ ghostVar γrl (1 : Qp).half true) ∗
    ∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗
      (ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, Perennial.EtcdGrove.Robust.dataPin g.γps γk))
  walBootNamed γ := iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γ i)
  walCreated γ := iprop(∃ h : WalH GF, Perennial.EtcdGrove.Robust.walHdlS γ h)
  walRmSt γ s := Perennial.EtcdGrove.Robust.walRmB γ s

/-- (finding 9 (a)) **The whole unlent receipt refutes the lent form** (`compX.unborn`'s right disjunct). -/
theorem compX_receipt_lent (γrl : GName) :
    ghostVar (GF := GF) γrl (1 : Qp) false ∗ ghostVar γrl (1 : Qp).half true ⊢ False := by
  iintro ⟨H1, H2⟩
  ihave %h := ghostVar_agree γrl false (1 : Qp) true (1 : Qp).half $$ H1 H2
  cases h

/-- (finding 9 (a)) **The not-born arm at the unlent receipt**: the whole receipt `false` (the slot's arms (ii), (iii),
(iii′)) gives `compX.unborn`'s raft state back (its lent form refuted), the snapshot map's part unchanged. -/
theorem compX_unborn_unlent (C : MemberCl) (id : w64) (c : DataN) (g : Perennial.EtcdGrove.Robust.DataG)
    (γrl : GName) :
    (compX (GF := GF) C id c g γrl).unborn ∗ ghostVar γrl (1 : Qp) false ⊢
      ghostVar γrl (1 : Qp) false ∗ raftState C.γ.cl id RaftState.init ∗
        ∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗
          (ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, Perennial.EtcdGrove.Robust.dataPin g.γps γk) := by
  simp only [compX]
  iintro ⟨⟨(Hr | Hl), Hm⟩, Hg⟩
  · iframe Hg Hr Hm
  · iexfalso; iapply compX_receipt_lent γrl; iframe Hg Hl

/-- (finding 9 (a)) **The not-born arm, lent**: the receipt's half and the snapshot map's part give `compX.unborn`
(its right disjunct). -/
theorem compX_unborn_lent (C : MemberCl) (id : w64) (c : DataN) (g : Perennial.EtcdGrove.Robust.DataG)
    (γrl : GName) :
    ghostVar (GF := GF) γrl (1 : Qp).half true ∗
        (∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗
          (ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∨ ∃ γk : GName, Perennial.EtcdGrove.Robust.dataPin g.γps γk)) ⊢
      (compX C id c g γrl).unborn := by
  simp only [compX]
  iintro ⟨Hl, Hm⟩
  isplitl [Hl]
  · iright; iexact Hl
  · iexact Hm

/-- (item (5), H7-d11 2026-12-09; SCAFFOLD's witness table) **One authority on the member's snapshot map**: the
not-born arm's resource `compX.unborn` and the data body's images before `member/snap` is made (`dataSnapsB … false`)
hold together, built from one allocation of raft's snapshot map `γd` (`C.γ.snapLoc id`, whole and empty: what
`slotProtoF` gives the member), the images' map allocated fresh, the snapshot directory's pin fresh and unset (its other
half returned, the handles' registry's). Non-vacuity of the pair since `dataSnapsB … false` holds no authority on `c.γd`;
before item (5) both held `ghostMapAuth γd 1 ∅`, so no state had both. (D26 (b) D4, #92 7609291060, 2026-12-11) No
images' map any more: `dataSnapsB … false` is the unset pin alone, and `c` is `c0`. -/
theorem compX_unborn_snapsB (C : MemberCl) (id : w64) (c0 : Perennial.EtcdGrove.Robust.DataN)
    (g0 : Perennial.EtcdGrove.Robust.DataG) (γrl : GName) (hd : C.γ.snapLoc id = some c0.γd) :
    ⊢ raftState C.γ.cl id RaftState.init -∗ ghostMapAuth c0.γd 1 (∅ : GMap w64 Unit) ==∗
      ∃ (c : Perennial.EtcdGrove.Robust.DataN) (g : Perennial.EtcdGrove.Robust.DataG),
        ⌜c.γd = c0.γd ∧ c.R = c0.R ∧ c.dd = c0.dd⌝ ∗
        Perennial.EtcdGrove.Robust.dataPinNone GName g.γps ∗
        Perennial.EtcdGrove.Robust.dataSnapsB c g false ∗ (compX C id c g γrl).unborn := by
  iintro Hr Hd
  imod dghostVar_alloc (GF := GF) (none : Option GName) with ⟨%γps, Hp⟩
  icases dghostVar_split γps (none : Option GName) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [Hp]
    with ⟨Hp1, Hp2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hp
  imodintro
  iexists c0, { g0 with γps := γps }
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitl [Hp1]; · unfold Perennial.EtcdGrove.Robust.dataPinNone; iexact Hp1
  isplitl [Hp2]
  · simp only [Perennial.EtcdGrove.Robust.dataSnapsB, Bool.false_eq_true, ↓reduceIte]
    unfold Perennial.EtcdGrove.Robust.dataPinNone; iexact Hp2
  simp only [compX]
  isplitl [Hr]; · ileft; iexact Hr
  iexists c0.γd
  isplitr; · ipureintro; exact hd
  ileft; iexact Hd

/-- **The generation's pending mark at a not-born phase** ((P)): at `.pending` (the first `Save` written in this
generation) the persistent `walPendG γpn`; before it the exclusive `walNoPendG γpn` (`walFresh_pend` spends it), as
two halves (W1, coordinator-approved 2026-12-09): the store keeps one, and the other is the store's or lent to the data
store's removal window (`walPendLent`; DataRep's `.first` arm holds it from `removeBackendDurably`'s unlink to its
return). -/
def compPendK (γpn γwt : GName) : WalFresh → IProp GF
  | .pending _ => Perennial.EtcdGrove.Robust.walPendG γpn
  | _ => iprop(Perennial.EtcdGrove.Robust.walNoPendH γpn ∗
      (Perennial.EtcdGrove.Robust.walNoPendH γpn ∨ Perennial.EtcdGrove.Robust.walPendLent γwt))

instance compPendK_timeless (γpn γwt : GName) (k : WalFresh) : Timeless (compPendK (GF := GF) γpn γwt k) := by
  cases k <;> unfold compPendK <;> infer_instance

/-- **The not-written mark as the store's pending mark at a not-pending phase**, both halves the store's. -/
theorem compPendK_noPend (γpn γwt : GName) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) :
    Perennial.EtcdGrove.Robust.walNoPendG (GF := GF) γpn ⊢ compPendK γpn γwt k := by
  iintro H
  icases Perennial.EtcdGrove.Robust.walNoPendG_halves γpn $$ H with ⟨H1, H2⟩
  cases k with
  | pending md => exact absurd rfl (hk md)
  | none =>
    simp only [compPendK]
    isplitl [H1]
    · iexact H1
    · ileft; iexact H2
  | unsaved md =>
    simp only [compPendK]
    isplitl [H1]
    · iexact H1
    · ileft; iexact H2

/-- (W1 rev., H7-d11 2026-12-09) **The store lends its second half** (at `removeBackendDurably`'s unlink): at a phase
not pending, the data store's window token refutes the store's `walPendLent` arm (`token_exclusive`), so the second half
is the store's; it goes to the window and the token to the store. -/
theorem compPendK_lend (γpn γwt : GName) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) :
    compPendK (GF := GF) γpn γwt k ∗ token γwt ⊢ compPendK γpn γwt k ∗ Perennial.EtcdGrove.Robust.walNoPendH γpn := by
  have h : compPendK (GF := GF) γpn γwt k = iprop(Perennial.EtcdGrove.Robust.walNoPendH γpn ∗
      (Perennial.EtcdGrove.Robust.walNoPendH γpn ∨ Perennial.EtcdGrove.Robust.walPendLent γwt)) := by
    cases k with
    | pending md => exact absurd rfl (hk md)
    | _ => rfl
  rw [h]
  iintro ⟨⟨H1, (H2 | Hl)⟩, Ht⟩
  · isplitl [H1 Ht]
    · isplitl [H1]
      · iexact H1
      · iright; unfold Perennial.EtcdGrove.Robust.walPendLent; iexact Ht
    · iexact H2
  · iexfalso
    unfold Perennial.EtcdGrove.Robust.walPendLent
    iapply token_exclusive γwt $$ Hl Ht

/-- (W1 rev., H7-d11 2026-12-09) **The window returns the lent half** (at the removal's return): the store's second
arm is its `walPendLent` (three halves of `walNoPendG` are refuted), which gives the token back to the data store. -/
theorem compPendK_return (γpn γwt : GName) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) :
    compPendK (GF := GF) γpn γwt k ∗ Perennial.EtcdGrove.Robust.walNoPendH γpn ⊢ compPendK γpn γwt k ∗ token γwt := by
  have h : compPendK (GF := GF) γpn γwt k = iprop(Perennial.EtcdGrove.Robust.walNoPendH γpn ∗
      (Perennial.EtcdGrove.Robust.walNoPendH γpn ∨ Perennial.EtcdGrove.Robust.walPendLent γwt)) := by
    cases k with
    | pending md => exact absurd rfl (hk md)
    | _ => rfl
  rw [h]
  iintro ⟨⟨H1, (H2 | Hl)⟩, H3⟩
  · iexfalso
    ihave H := Perennial.EtcdGrove.Robust.walNoPendH_join γpn $$ [H1 H2]
    · isplitl [H1]
      · iexact H1
      · iexact H2
    iapply Perennial.EtcdGrove.Robust.walNoPendH_noPend γpn
    isplitl [H3]
    · iexact H3
    · iexact H
  · isplitl [H1 H3]
    · isplitl [H1]
      · iexact H1
      · ileft; iexact H3
    · unfold Perennial.EtcdGrove.Robust.walPendLent; iexact Hl

/-- (S0 finding 12, coordinator-E #84 7581368028) **The store's halves of the generation's not-born mark at a not-born
phase `k`**: one half always; the other the store's too, or (at a phase not `.pending`) the run's keep slot's, at its
arms before `newRaftNode` (the slot gives it back there, before raft's first `Save`). -/
def compUnbornK (γbn : GName) (k : WalFresh) : IProp GF :=
  iprop(Perennial.EtcdGrove.Robust.walUnbornH γbn ∗
    (Perennial.EtcdGrove.Robust.walUnbornH γbn ∨ ⌜∀ md, k ≠ .pending md⌝))

instance compUnbornK_timeless (γbn : GName) (k : WalFresh) : Timeless (compUnbornK (GF := GF) γbn k) := by
  unfold compUnbornK Perennial.EtcdGrove.Robust.walUnbornH; infer_instance

/-- At two phases neither pending, the store's halves read alike. -/
theorem compUnbornK_notPend (γbn : GName) (k k' : WalFresh) (hk' : ∀ md, k' ≠ .pending md) :
    compUnbornK (GF := GF) γbn k ⊢ compUnbornK γbn k' := by
  unfold compUnbornK
  iintro ⟨H1, (H2 | -)⟩
  · iframe H1; ileft; iexact H2
  · iframe H1; iright; ipureintro; exact hk'

/-- The not-born mark as the store's halves, the slot's half given out (a fresh boot's allocation, at a phase not
pending). -/
theorem compUnbornK_alloc (γbn : GName) (k : WalFresh) (hk : ∀ md, k ≠ .pending md) :
    Perennial.EtcdGrove.Robust.walUnbornG (GF := GF) γbn ⊢
      compUnbornK γbn k ∗ Perennial.EtcdGrove.Robust.walUnbornH γbn := by
  iintro H
  icases Perennial.EtcdGrove.Robust.walUnbornG_halves γbn $$ H with ⟨H1, H2⟩
  unfold compUnbornK
  isplitl [H1]
  · isplitl [H1]
    · iexact H1
    · iright; ipureintro; exact hk
  · iexact H2

/-- **The store's lifecycle half, not born** (this generation's): the member's lifecycle half at the store's phase
`w.fresh?`, the generation's not-born mark `walUnbornG γbn` (exclusive; the birth spends it, `walFresh_birth`) and its
pending mark at the phase (`compPendK`: `walPendG γpn` once the first `Save` is written). (S0 finding 12, coordinator-E
#84 7581368028) The not-born mark as two halves: the store keeps one (`walUnbornH`); the other is the store's too, or
the run's keep slot's at its arms before `newRaftNode` (the slot gives it back there, before raft's first `Save`), so
at `.pending` both are the store's: the right disjunct says the phase is not pending. -/
def compWalLifeU (γwf γbn γpn γwt : GName) (w : WalAbs) : IProp GF :=
  iprop(∃ k : WalFresh, ⌜w.fresh? = some k⌝ ∗ Perennial.EtcdGrove.Robust.walFresh γwf (1 : Qp).half k ∗
    compUnbornK γbn k ∗ compPendK γpn γwt k)

/-- **The WAL store's lifecycle half against its abstract state** (I_comp_crash (b), lead-approved 2026-12-09): the
store's half of `walFresh` at the phase `w.fresh?` names, or, once born, the persistent `walSaved`. It rides the WAL
store's representation in `keep`/`code` (`walRepR … w ∗ compWalLife γwf w`), so an update of the store's `w` that moves
the phase (`Create`, the first `Save`'s write, its sync: n4b's ops) moves this half in the same update (`walFresh_update`,
`walFresh_birth`), and a crash reads the member's lifecycle off the store's state. -/
def compWalLife (γwf γbn γpn γwt : GName) (w : WalAbs) : IProp GF :=
  iprop(compWalLifeU γwf γbn γpn γwt w ∨
    (∃ md : WalMeta, ⌜w.born⌝ ∗ walSaved γwf md ∗ Perennial.EtcdGrove.Robust.walBornG γbn))

instance compWalLifeU_timeless (γwf γbn γpn γwt : GName) (w : WalAbs) :
    Timeless (compWalLifeU (GF := GF) γwf γbn γpn γwt w) := by
  unfold compWalLifeU Perennial.EtcdGrove.Robust.walFresh; infer_instance

instance compWalLife_timeless (γwf γbn γpn γwt : GName) (w : WalAbs) :
    Timeless (compWalLife (GF := GF) γwf γbn γpn γwt w) := by
  unfold compWalLife walSaved Perennial.EtcdGrove.Robust.walBornG; infer_instance

/-- **The generation's birth mark refutes the not-born arm** (walBornG's exclusivity at `compWalLife`). -/
theorem compWalLifeU_born (γwf γbn γpn γwt : GName) (w : WalAbs) :
    Perennial.EtcdGrove.Robust.walBornG (GF := GF) γbn ∗ compWalLifeU γwf γbn γpn γwt w ⊢ False := by
  unfold compWalLifeU compUnbornK
  iintro ⟨#Hb, ⟨%k, -, -, ⟨Hu, -⟩, -⟩⟩
  iapply Perennial.EtcdGrove.Robust.walBornG_unbornH γbn $$ [Hu]
  iframe Hb Hu

/-- **Under the generation's birth mark, the store's lifecycle half is its born arm.** -/
theorem compWalLife_born (γwf γbn γpn γwt : GName) (w : WalAbs) :
    Perennial.EtcdGrove.Robust.walBornG (GF := GF) γbn ∗ compWalLife γwf γbn γpn γwt w ⊢
      ∃ md : WalMeta, ⌜w.born⌝ ∗ walSaved γwf md := by
  unfold compWalLife
  iintro ⟨#Hb, (Hu | ⟨%md, %hb, #Hs, -⟩)⟩
  · iexfalso
    iapply compWalLifeU_born γwf γbn γpn γwt w
    iframe Hb Hu
  · iexists md
    iframe Hs
    ipureintro; exact hb

/-- **The first start's exclusive area rows** (gap 2, the H7 lead's ruling 2026-12-09): what `wal.Create.specSrv` and the
data directory's first open take, which the start's `memberAreasFresh0` gives and the components' rest does not hold:
the WAL area's exclusive rows (`walAreaFreshAK`: the root's claim, durability, reservation, call permission, unlocked
token), its crash token, and the data directory `dd`'s path claim and call permission (at the area's instances and roots;
`dataIdle` holds its names' claim). -/
def compFirstRows (a : WalA GF) (dd : GoString) : IProp GF :=
  iprop(walAreaFreshAK a (srvWalDirOf dd) ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(WalFs.walCrashTok (W := a.W) ∗
       ∃ jd : Fs.Ino, Fs.osPathS a.R dd (DFrac.own 1) jd ∗ Fs.osCallPerm (Fs.callKey a.R dd) 1)))

/-- **A crash-made fresh disk's area rows** (P-C6 point 3, the H7 lead's ruling 2026-12-09, from the coordinator's;
H7-restcrash): the WAL area's crash token and its exclusive rows in a first start's leftovers' three forms (fresh, blank
named, blank unnamed) and (area D, ledger 2026-12-09) a fourth, a named blank WAL that may be torn
(`walAreaTornAK`, its files `walRepCF`'s right disjunct): `wal.bootResLeftKA`'s WAL half with the token, as the slot's twin holds it
(`MemberSlotAlloc.lean:230`; the data side is `dataIdle`'s, so `dataAreaLeftK` stays out). What a crash of a fresh
member leaves (`memberWal_crashLeft`, at `I_comp_crash`'s and `I_comp_restCrash`'s fresh cases), and what P-C6's
`.fresh` boot at a crash-made disk takes. With them, as `compFirstRows`, the data directory `dd`'s path claim and call
permission (the H7 lead's ruling 2026-12-09, so that `dataBootF` has one form for both disks): after a crash, `dd` a
root, the claim from the new generation's shared mode (`Fs.osPathS_root`) and the permission from `memberWal_crashLeft`'s
call permissions of every root but the area's. ((α), coordinator-approved 2026-12-09, ledger "compLeftRows' call
permission") The permission whole only while `member/snap` is absent; once it exists, `dataIdleFresh`'s third arm holds
its shares (`dataSnapCall`, `snapDirRaw`: `dd` is a root, so the snapshot directory's key is `dd`'s), and this row holds
the durable spine `member/snap` instead, the witness that the data directory is in that arm, where `dataBootF`
reassembles the permission. -/
def compLeftRows (a : WalA GF) (dd : GoString) : IProp GF :=
  iprop((letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) ∗
    (walAreaFreshAK a (srvWalDirOf dd) ∨ walAreaBlankAK a (srvWalDirOf dd) ∨ walAreaUnnamedAK a (srvWalDirOf dd) ∨
      Perennial.EtcdGrove.Robust.walAreaTornAK a (srvWalDirOf dd)) ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(∃ jd : Fs.Ino, Fs.osPathS a.R dd (DFrac.own 1) jd ∗
       (Fs.osCallPerm (Fs.callKey a.R dd) 1 ∨ ∃ js : Fs.Ino, osSpineDur jd [go!"member", go!"snap"] js))))

/-- **The WAL area's leftovers for the custody** (the H7 lead's ruling 2026-12-09, `memBootFK.law`'s first premise): the
area's exclusive rows at a fresh disk, whichever way it was made (a first start's `walAreaFreshAK`, or what a crash
left, area D's torn blank WAL included), without the area's crash token (the boot gives it to the WAL store's fresh arm, P-C6 point 1) or the data
directory's rows (`dataBootF`'s). -/
def compLeftAK (a : WalA GF) (dd : GoString) : IProp GF :=
  iprop(walAreaFreshAK a (srvWalDirOf dd) ∨ walAreaBlankAK a (srvWalDirOf dd) ∨ walAreaUnnamedAK a (srvWalDirOf dd) ∨
      Perennial.EtcdGrove.Robust.walAreaTornAK a (srvWalDirOf dd))

/-- (hKBnone (C′), 2026-12-10) **The lineage witness beside a blank WAL named durably**: the shot side (`Create`
returned, the backend may be written), or the unshot witness with the backend at a phase `.none` admits. -/
def walKBU (C : CoupleCtx) (KBn KBs : IProp GF) (b : DbFresh) : IProp GF :=
  iprop(KBs ∨ (⌜phaseOk C .none b⌝ ∗ KBn))

/-- **The WAL at rest at a fresh disk, with the unnamed window tied to the backend** ((b), coordinator's ruling
2026-12-09 replacing (a); ledger "the unnamed window of an unsaved WAL"): `walRepC a w`, and at an unsaved WAL
(`w = made md []`, `k = unsaved md`) in its closed form, the WAL's incarnation `i` named durably (`WalFs.walNamed a.dir
i`: `Create`'s parent fsync done, `walCreateEnd`, `CreateU.lean:82`) or the backend still at a phase `.none` admits
(`phaseOk C .none b`: `Create`'s rename done, its parent fsync not, wal.go:227/:269, and `NewServer` commits the backend
only after `Create` returns, bootstrap.go:102/:308-319). The files' form (`walFilesK`) holds `walNamed` already. Other
phases: `walRepC` unchanged. The files' arm mirrors `walRepC`'s (the Discard helper's `walFilesK` form).
(Gap 4, ruling (b), ledger 2026-12-09) With the WAL unnamed at `k = .unsaved`, `phaseOk` gives nothing, so the "backend
blank or meta-only" fact comes only from arm 1's `walNamed ∨ phaseOk C .none b` (gap 5's ruling (b)), and `hNoWal`
reads it from there. Arm 1 must not be simplified away.
(#92 tornwin, 2026-12-10, coordinator-E #92 7581036089; ledger "#92 tornwin") At `.none`, `walNoneT`: `walRepC .none`
or an unnamed WAL with nothing saved, not known clean (`walNoneU`), what a crash in `wal.Discard`'s window on a torn WAL
leaves (`unsaved.go:114-117` at etcd `ffcd2bf`: the rename visible after a kill, which a later power loss may revert,
`AbsDisk/Impl.lean`'s `walCrash`). (#92 D22 part 3, item 6, A1 step 5, 2026-12-11) At `.none` and at an unsaved WAL,
the generation's start fact of the WAL directory (`walPreOk`), which the boot's fresh store carries (`walBootF`). -/
def walRepCF (C : CoupleCtx) (KBn KBs : IProp GF) (b : DbFresh) (a : WalA GF) : WalAbs → IProp GF
  | .none => iprop(Perennial.EtcdGrove.Robust.walNoneT a ∗ KBn ∗ Perennial.EtcdGrove.Robust.walPreOk a)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ Perennial.EtcdGrove.Robust.walPreOk a ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
          ⌜walNoSaveD d ∧ d.metadata = md⌝ ∗ ((WalFs.walNamed a.dir i ∗ walKBU C KBn KBs b) ∨
            (⌜phaseOk C .none b⌝ ∗ KBn))) ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗
          ⌜md = walMetaEnc id cid⌝ ∗ walKBU C KBn KBs b ∗ Perennial.EtcdGrove.Robust.walPreLone a)))
  | .made md (c :: H) m => walRepC a (.made md (c :: H) m)

/-- (Area D) **A torn blank WAL's closed files cross a crash into `walRepCF`'s right disjunct**, at any backend phase
`b'` (the disjunct carries no `phaseOk`): `walFilesK_nil_crash_pre` (with `walPreLone`). -/
theorem walRepCF_torn_crash (C : CoupleCtx) (KBn KBs : IProp GF) (b' : DbFresh) (a : WalA GF) (W' : WalFs.WalGS GF)
    (md : WalMeta) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ [] false ∗ ⌜md = walMetaEnc id cid⌝ ∗
        Perennial.EtcdGrove.Robust.walPreLone a) ∗
      walKBU C KBn KBs b' ⊢
      walRepCF C KBn KBs b' { a with W := W' } (.made md [] 0) := by
  iintro ⟨Hc, Hf, HK⟩
  ihave H := Perennial.EtcdGrove.Robust.walFilesK_nil_crash_pre a W' md $$ [Hc Hf]
  · iframe Hc Hf
  simp only [walRepCF]
  isplitr
  · ipureintro; trivial
  icases H with ⟨%i, %σ, %id, %cid, Hk, %hmd, #Hpl⟩
  isplitr
  · iapply Perennial.EtcdGrove.Robust.walPreOk_of_lone; iexact Hpl
  iright
  iexists i, σ, id, cid
  iframe Hk HK Hpl
  ipureintro; exact hmd

/-- `walRepC .none` is a `walRepCF … .none` (`walNoneT`'s first two disjuncts), with the unshot witness. -/
theorem walRepCF_none (C : CoupleCtx) (KBn KBs : IProp GF) (b : DbFresh) (a : WalA GF) :
    walRepC a .none ∗ KBn ∗ Perennial.EtcdGrove.Robust.walPreOk a ⊢ walRepCF C KBn KBs b a .none := by
  iintro ⟨H, HK, #Hpo⟩
  simp only [walRepCF]
  iframe HK Hpo
  iapply Perennial.EtcdGrove.Robust.walRepC_noneT a $$ H

/-- **(P) The pending mark refutes a not-born phase before the first `Save`'s write** (`walPendG`'s exclusivity at
`compWalLifeU`): the phase is `.pending`. -/
theorem compWalLifeU_pend (γwf γbn γpn γwt : GName) (w : WalAbs) :
    Perennial.EtcdGrove.Robust.walPendG (GF := GF) γpn ∗ compWalLifeU γwf γbn γpn γwt w ⊢
      ⌜∃ md, w.fresh? = some (.pending md)⌝ := by
  unfold compWalLifeU
  iintro ⟨#Hp, ⟨%k, %hk, -, -, Hk⟩⟩
  cases k with
  | pending md => ipureintro; exact ⟨md, hk⟩
  | none =>
    iexfalso
    unfold compPendK
    icases Hk with ⟨Hk, -⟩
    iapply Perennial.EtcdGrove.Robust.walPendG_noPendH γpn
    iframe Hp Hk
  | unsaved md =>
    iexfalso
    unfold compPendK
    icases Hk with ⟨Hk, -⟩
    iapply Perennial.EtcdGrove.Robust.walPendG_noPendH γpn
    iframe Hp Hk

/-- **(P) The crash reads the generation's mark off the store's lifecycle half**: at a pending or born phase, the
half lends a mark `Q` that refutes the run's keep slot's half of the not-born mark (S0 finding 12): the persistent
`walBornG γbn` once born, else (`.pending`, where the store holds both halves) `walPendG γpn` with the whole not-born
mark `walUnbornG γbn`; the half is back once `Q` is. -/
theorem compWalLife_mark (γwf γbn γpn γwt : GName) (w : WalAbs)
    (hw : (∃ md, w.fresh? = some (.pending md)) ∨ w.born) :
    compWalLife (GF := GF) γwf γbn γpn γwt w ⊢ ∃ Q : IProp GF,
      ⌜Q ∗ Perennial.EtcdGrove.Robust.walUnbornH γbn ⊢ False⌝ ∗ Q ∗ (Q -∗ compWalLife γwf γbn γpn γwt w) := by
  unfold compWalLife compWalLifeU compUnbornK
  iintro (⟨%k, %hk, Hf, ⟨Hu, Hu2⟩, Hk⟩ | ⟨%md, %hb, #Hs, #Hb⟩)
  · cases k with
    | pending md =>
      icases Hu2 with (Hu2 | %hnp)
      · ihave Hg := Perennial.EtcdGrove.Robust.walUnbornH_join (GF := GF) γbn $$ [Hu Hu2]
        · iframe Hu Hu2
        iexists iprop(Perennial.EtcdGrove.Robust.walUnbornG (GF := GF) γbn)
        isplitr
        · ipureintro; exact Perennial.EtcdGrove.Robust.walUnbornG_unbornH γbn
        iframe Hg
        iintro Hg
        icases Perennial.EtcdGrove.Robust.walUnbornG_halves γbn $$ Hg with ⟨Hu, Hu2⟩
        ileft; iexists (WalFresh.pending md)
        isplitr
        · ipureintro; exact hk
        iframe Hf Hk Hu
        ileft; iexact Hu2
      · exact absurd rfl (hnp md)
    | none =>
      exfalso
      rcases hw with ⟨md, hmd⟩ | hb
      · rw [hk] at hmd; cases hmd
      · rcases w with _ | ⟨_, _ | ⟨_, _⟩, _ | _⟩ <;> simp_all [WalAbs.fresh?, WalAbs.born]
    | unsaved md' =>
      exfalso
      rcases hw with ⟨md, hmd⟩ | hb
      · rw [hk] at hmd; cases hmd
      · rcases w with _ | ⟨_, _ | ⟨_, _⟩, _ | _⟩ <;> simp_all [WalAbs.fresh?, WalAbs.born]
  · iexists iprop(Perennial.EtcdGrove.Robust.walBornG (GF := GF) γbn)
    isplitr
    · ipureintro; exact Perennial.EtcdGrove.Robust.walBornG_unbornH γbn
    iframe Hb
    iintro -
    iright; iexists md
    isplitr
    · ipureintro; exact hb
    iframe Hs

end split

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The member's geometry** (G1-G5, the H7 lead's approval 2026-12-09; pure, on the data names `c` and the WAL area `a`):
the data directory is not the WAL area's root, the area's root is a root, the WAL directory is `r/wal`, the data
directory is a clean absolute path (so `config.snapDirOf c.dd = joinPath c.dd [member, snap]`, `snapDirOf_joinPath`),
and the snapshot files' paths fit. What the components' crash (`compCrash_tree`) takes of the tree; carried by the disk
(`compDiskF`/`compDiskI`) and the keep, unchanged across a crash (the area at new names `{a with W := W'}`); discharged at
the first start (`I_comp_first`: the slot's `hrne`/`hrR`/`hdir`'s `InArea`/`hsd`/`hfit`, from `memberDistFacts` and
`configRepr`). -/
def compGeo (c : Perennial.EtcdGrove.Robust.DataN) (a : WalA GF) : Prop :=
  c.dd ≠ a.r ∧ (a.r, a.jr) ∈ a.R ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath c.dd ∧
    (∀ i, Fs.PathFits (snap.snapDBPath (config.snapDirOf c.dd) i)) ∧
    (a.dir = srvWalDirOf c.dd ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir)

/-- **The disk at a first-start state**: the components at rest with `absOf … = .fresh` (the WAL `none` or a WAL with
nothing saved: `absOf` is `.fresh` at every raft state then), the member's halves of the two lifecycles at a `phaseOk`
phase, not a pending birth (a crash resolves it, `walAbsCrash_pending`), and the first start's non-area rows. The data
component's roots are the WAL area's (`N.c.R = a.R`: one machine, one root set; the H7 lead's ruling 2026-12-09, which
the keep carries for the crash). (Ruling (A), H7-walarm 2026-12-09) The area's invariants `walAreaInv a`, for the keep
(`compKeep`): `walAreaOk`'s part, which the area at a first start holds (`walAreaFreshA`/`walAreaBlankA`,
`memberWal_crashLeft`); no crash token: the closed arm `walClosedK` is `False` at a fresh `w`, and the token is the
run's (`srvWalKeep`) once the area is opened. (Gap 2, the H7 lead's ruling 2026-12-09) And a "first, not yet booted"
arm: the first start's exclusive area rows `compFirstRows` (`I_comp_first` gives them, for the first `NewServer`'s
`wal.Create`), or nothing (a `.fresh` disk a crash made; the crash's leftovers form is P-C6's open point 3). ((b), 2026-12-09) The WAL at rest as
`walRepCF`: an unsaved WAL is named durably, or the backend is at a phase `.none` admits. (P23′, approved by E,
#92 7609028534) The file system's invariants `Fs.osInv ∗ Fs.osAboveInv` at the program's instances, for the data
store's first open (`dataBootF` folds them into `dataCodeFxE`, whose two `TouchDirAll`s take them): the first boot's
from the machine's start and `memberAreasFresh`, a crash-made disk's from the crash (`osInv` of the new generation,
`osAboveInv` from `memberWal_crashBoot`), as the restart side keeps them. -/
def compDiskF (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (a : WalA GF) (w : WalAbs) (d : DataAbs) (k : WalFresh) (b : DbFresh),
    -- (#92 item 4, gaps 1 and 2, proving-2's ruling 7575762587; ledger 2026-12-10) the snapshot map's name, and the
    -- member's stage tied to the data at rest; (gap 5) the data directory is not its WAL root (`dataDirs`' conjunct)
    ⌜N.c.dd = cfg.DataDir' ∧ P.walA L a ∧ N.c.R = a.R ∧ compGeo N.c a ∧ C.γ.snapLoc id = some N.c.γd ∧ N.c.dd ≠ N.c.rw ∧
      absOf RaftState.init w d = .fresh ∧ w.fresh? = some k ∧
      (∀ md, k ≠ .pending md) ∧ phaseOk P.cl.C k b ∧ freshTie P.cl.C d b⌝ ∗
    walRepCF P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) b a w ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗
      Fs.osInv (L := atCtx L) ∗ Fs.osAboveInv (L := atCtx L) ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗
    dataIdle L N.c (P.cl.at N.γkb) false d ∗ dataCarry L N.c (P.cl.at N.γkb) false d ∗ dataFresh N.c.γf (1 : Qp).half b ∗
    compRestF C id ∗ (compFirstRows a N.c.dd ∨ compLeftRows a N.c.dd))

/-- (#92 D28 (1) (α)) **What a crash carries reads no generation key**: the carry, the idle rows and the window's carry
read the client's carried payload `KBc0`, its index, lifecycle context and owner side, the same at `atK γ κ` as at
`.at γ` (definitionally). -/
theorem dataCarry_atK (F : DataClF GF) (γ : GName) (κ : F.Key) (L : GooseLocalGS GF) (c : DataN) (b : Bool)
    (d : DataAbs) : dataCarry L c (F.atK γ κ) b d ⊣⊢ dataCarry L c (F.at γ) b d := .rfl

theorem dataIdle_atK (F : DataClF GF) (γ : GName) (κ : F.Key) (L : GooseLocalGS GF) (c : DataN) (b : Bool)
    (d : DataAbs) : dataIdle L c (F.atK γ κ) b d ⊣⊢ dataIdle L c (F.at γ) b d := .rfl

theorem dataCarryAt_atK (F : DataClF GF) (γ : GName) (κ : F.Key) (L : GooseLocalGS GF) (c : DataN) (g : DataG)
    (ph : Perennial.EtcdGrove.Robust.DataPh) (b : Bool) (d : DataAbs) :
    Perennial.EtcdGrove.Robust.dataCarryAt L c (F.atK γ κ) g ph b d ⊣⊢
      Perennial.EtcdGrove.Robust.dataCarryAt L c (F.at γ) g ph b d := .rfl

/-- **The disk at an image `ws`**: the components at rest with `absOf ws.S … = .image ws` (the WAL's saved arm, the
data at rest for a born member), the birth's persistent exports, (#92 P15 (i-a)) the lineage's shot side, and the image's
non-area rows at `ws`. The data
component's roots are the WAL area's (`N.c.R = a.R`, as `compDiskF`). (Ruling (A), applied by H7-walarm 2026-12-09)
The WAL area's crash token and its invariants `walAreaInv a`, made at the crash (`walInv_crash`, `walBootCrash`;
`walRepR_closed_crashA`); `walBootR.law` passes the token to the closed arm, and `compKeep`/`compCode` keep
`walAreaInv n.a` beside the WAL store (`walStoreR_handle` takes it). -/
def compDiskI (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) (ws : DiskImage) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (a : WalA GF) (w : WalAbs) (d : DataAbs) (md : List w8),
    ⌜N.c.dd = cfg.DataDir' ∧ P.walA L a ∧ N.c.R = a.R ∧ compGeo N.c a ∧ absOf ws.S w d = .image ws ∧
      C.γ.snapLoc id = some N.c.γd⌝ ∗
    walRepC a w ∗ (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) ∗
      Perennial.EtcdGrove.Robust.walAreaInv a ∗
    dataIdle L N.c (P.cl.at N.γkb) true d ∗ dataCarry L N.c (P.cl.at N.γkb) true d ∗
    walSaved N.γwf md ∗ dataBorn N.c.γf ∗
    -- (#92 P15 (i-a), E #92 7616260380) the lineage's shot side, from the born member invariant's crash: the restart's
    -- member invariant at its born arm keeps it (`memBootR.law`)
    P.cl.KBshot N.γkb ∗
    compRestI C id γm ws.σ ws.D ws.S)

/-- (#92 H7-lend2 2026-12-09, ledger "bootRestartS.kept/.recover tie the data store") **An image's disk ties its data
store to the member**: the premise `dc.dd = cfg.DataDir' ∧ γ.snapLoc id = some dc.γd` of `bootRestartS.kept` and
`bootRestartS.recover` (BootRestartComp.lean), at the disk's store `dc := N.c` and the member's raft names `γ := C.γ`.
(A witness: `bootRestartS` has no users yet.) -/
theorem compRestartTie (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) (ws : DiskImage) :
    compDiskI C cfg id P γm L ws ⊢ ∃ N : CompN, ⌜N.c.dd = cfg.DataDir' ∧ C.γ.snapLoc id = some N.c.γd⌝ := by
  unfold compDiskI
  iintro ⟨%N, %a, %w, %d, %md, %h, -⟩
  iexists N
  ipureintro
  exact ⟨h.1, h.2.2.2.2.2⟩

/-- The disk, by the abstract state's case. -/
def compDisk (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) : MemberDur → IProp GF
  | .fresh => compDiskF C cfg id P L
  | .image ws => compDiskI C cfg id P γm L ws

/-- **The keep's ids row** (Q2, coordinator-approved 2026-12-09, H7-restcrash): a not-born crash regenerates the first
start's rows `compRestF` (as B4-F0, `MemberFirstF0.lean`) from the member's prefix's facts (`idPfxOk`, the prefix's
invariant `idPfxInv`, `idPfxInv_crash`) and its node's boot fact (`nodeBootG`), as `memberSlotIds`; the snapshot
location's tie `C.γ.snapLoc id = some γd` (at the data component's `γd`) in every case (the coordinator, 2026-12-09: what a
restart's `bootRestartS` takes; an image's boot reads it off `compDiskI`); a born generation (the WAL store's birth mark `walBornG γbn`, which refutes the not-born crash's
`walUnbornG`) needs none, so an image's boot gives its birth mark instead. Persistent. -/
def compIdsK (C : MemberCl) (id : w64) (γd γbn : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(⌜C.γ.snapLoc id = some γd⌝ ∗ (Perennial.EtcdGrove.Robust.walBornG γbn ∨
    (⌜idPfxOk (idPfxOf (W16 (uint.Z id)))⌝ ∗ idPfxInv C.gen (idPfxOf (W16 (uint.Z id))) ∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl)))

instance compIdsK_persistent (C : MemberCl) (id : w64) (γd γbn : GName) (L : GooseLocalGS GF) :
    Persistent (compIdsK (GF := GF) C id γd γbn L) := by
  unfold compIdsK; infer_instance

/-- **The keep**: the cluster's facts, and the running generation's stores at their names `n` (P-C2) with their crash
tokens (the data store `isDataStore` at `n.g`, the WAL store `walStore` at `n.γw` over `walRepR n.a n.γk n.γhw` (P-C1:
closed, or open at the handle the one-shot `γhw` names) with the store's lifecycle half `compWalLife`), the member
invariant with its crash token, and the run's keep slot `P.srvK` at `n.γs` with its token (raft's durability and the WAL area's keep, which
`NewServer` allocates; the raft arm's crash token is in its arms, since raft's `νk.x` must be the one inside
`srvDurKeep`). (The H7 lead's ruling 2026-12-09) The data component's roots are the WAL area's, `N.c.R = n.a.R`
(this generation's custody: one machine, one root set; the crash's tree step needs it), from the disk (`compDiskI`/
`compDiskF`). ((a′), H7-d11 2026-12-09) The data store's guard is the WAL store's birth mark, `n.g.γbn = n.γbn` (the
not-born crash hands `compWalLife`'s `walUnbornG n.γbn` to the data body as `dataUnbornIn n.g`); (W1, 2026-12-09) its
removal window's lent half is the WAL store's pending mark's, `n.g.γpn = n.γpn`. Provisional: `keep`
and `code` name the stores separately (both `∃`); M3 ties them (a pin at `γm`). -/
def compKeep (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(memberCrash.memberClusterFacts C ∗
    ∃ (N : CompN) (n : CompRN GF) (γt γtw γtm : GName),
      ⌜N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a ∧ n.g.γbn = n.γbn ∧ n.g.γpn = n.γpn⌝ ∗
      isDataStore N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗ token (GF := GF) γt ∗
      walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w))
        (token (GF := GF) γtw) ∗ Perennial.EtcdGrove.Robust.walAreaInv n.a ∗ compIdsK C id N.c.γd n.γbn L ∗ token (GF := GF) γtw ∗
      memberInvR (compX C id N.c n.g n.γrl) P.cl.C ((P.cl.at N.γkb).KBnone) (P.cl.KBshot N.γkb) N.γwf N.c.γf γtm n.γnm n.γhw n.γds ∗ token (GF := GF) γtm ∗
      P.srvK L N n ∗ token (GF := GF) n.γs)

/-- **The boot program's side** (`slotCode`'s shape at the component handles): the two stores, the data directory's
custody over them (`P.dirC`), raft's log invariant, the request ids and the KV member, at request names whose KV names
agree with the cluster's, raft's names the member's (at the registry `r`), auth off, the directory state's mode. -/
def compCode (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) (ds : MemberDur) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (n : CompRN GF) (γt γtw r : GName) (dsd : DirState) (ρ : ReqNames) (E₀ : apply.AEnv GF),
    ⌜N.c.dd = cfg.DataDir' ∧ slotDirOf C.ctxs ds dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
      ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
    isDataStore N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗
    walStore (L := atCtx L) walStoreN n.γw (fun w => iprop(walRepR n.a n.γk n.γhw n.γhw2 n.γnm n.γds w ∗ compWalLife N.γwf n.γbn n.γpn n.g.γwt w))
      (token (GF := GF) γtw) ∗ Perennial.EtcdGrove.Robust.walAreaInv n.a ∗
    P.dirC L N n ρ dsd ∗
    srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **The components as a member-disk interface.** (S1, d26b 2026-12-11) Its protocol state is `compProto`
(`slotProto` until then). -/
abbrev I_comp (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF) :
    MemberDiskI GF where
  disk γm L ds := compDisk C cfg id P γm L ds
  proto γm L ds := compProto (hG := ⟨G, atCtx L⟩) C id γm ds
  keep := compKeep C cfg id P
  code := compCode C cfg id P

end defs


end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
