/-
**`bootstrap`'s first-start contract over the keep slot: the target text** (hNS H3, 2026-12-07; ledger "hNS H3: the
first start's crash-mode boot contract"; coordinator-E #84 7467644147 (H7 proves it, no trusted twin), 7469560227 (Q1:
theorem A takes it as the open law `bootstrap.firstK.law`, hypothesis `hBK`; Q2: `bootOkK` generalizes `bootOk` in
place); the draft `/shared/tmp/zeldovich-coordinator/nomode-n3/hns/h3-draft.md`). Lean-first.

`bootstrapContractF` (`InvBoot.lean`) hands `bootstrap` fresh areas (`wal.bootRes`) and opens the backend in plain
mode. A member whose data directory a generation's keep slot holds (`srvMemberDir (.gen …) (.fresh _)`) has a first
start's leftovers instead, half of each claim in the slot, and the slot's flips happen inside `bootstrap` (`e` at the
backend's open, `bootstrap.go:102`; `blank` at `wal.Create`'s success, `:233`→`wal.go:286`), so that contract cannot be
instantiated from the slot. `bootstrapContractK` is its restatement over the slot (the draft's §1 walks the Go code
with the slot step at each line):

* **pre**, in place of `wal.bootRes cfg`: the callee's side of the leftovers at the witness's WAL area (`wal.bootResLeftKA kp.h.toWalA`), the slot at the
  generation `L` with code's half of its phase at `.first false false false`; the caller's witness `kp` (its caller
  fields, `srvKPayEq`; the key holds of every witness agreeing with it), `γc` pending and the payload's initial
  resource `Ki`; the crash-mode open's mode (`srvFirstMd`, at every inode the open names or creates) with its payload
  step law, saved certificate predicate and certificate law; the caller's laws (O1)-(O3) (`srvOpenKbLaw`,
  `srvRehandleKbLaw`, `srvPreImgLaw`), which turn the open's outputs into the slot's backend keep; (hNS H7, N4 T4
  rev. 2, 2026-12-08) the crashed-side token `token γt` at the key's `γo` and the leftover law (O4) `srvOpenLeftLaw`,
  which the slot's `db` row holds from the open's commit point to the `e` flip (`dbOpenF`);
* **post**: on success the record at the crash-mode open's tag `some k.i0` and the created WAL `h` (`bootOkK`, six
  rows lent: the WAL's history handle and crash token, the name `db` and the data directory's other halves stay in the
  slot), the witness `k`, the open's commit invariant at the caller's mode, `γc` shot, and code's phase half at
  `.first false false true`; on an error, the phase half at some phase. The frame `R`, the link `Lk` and the row `Ir`
  are `bootstrapContractF`'s.

Over hf0e's Q3 `γc` (`e1d1042513`: a `dghostVar` over `Option SrvOpenKeyT`, pending `none`, shot at the witness's
`srvOpenKey`), so that the post's shot and the slot's row agree on the witness's open-fixed key; the identification of
the slot's witness with the post's from it (the draft's F3, an injectivity lemma over `srvOpenKey` and `srvKPayEq`) is
H4's. Generic in the slot's
keeps `KbL`/`KbcL`: the server's backend keep (`bkImage.KeepB`) is dist/crash's, which discharges (O1)-(O3) by
unfolding it. Not yet proved (H7: the lent `TouchDirAll`s and probe, a create-capable crash-mode backend open, a lent
`wal.Create` with an update at its success, the draft's §5); open points recorded there: F5 (`wal.Unsaved`'s `false`
and error answers on a blank WAL reach the restart branch in the model), Q4 (the name `db`'s claim split, as B4-R
settles it). No axiom reaches this module.

Also here: the `rfl` checks that `bootOk` is `bootOkK … none` at each boot axiom's instance (coordinator-E #84
7469560227, Q2).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KeepSlotRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootValues
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section witness
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **A first start's witness agrees with the caller's `kp` on the fields the caller fixes before `bootstrap`**: raft's
names, the writer's names, raft's WAL names, the snapshot directory's map, the removal counter and T3's one-shots. The
server's payload (`bkImage.srvKBF`, T1) reads only these; the backend open fixes `γb`, `i0`, `J`, `jd`, and
`wal.Create` fixes `h`, `cid`. (hNS H4, 2026-12-07; Q-C, etcd-grove-03 #84 7471796484) Of raft's WAL names only the
snapshot hook `νk.sd` (the names `νk` are bound at the `n` flip, where `newRaftNode` allocates them), and the WAL
area (the key `srvKeyF` pins it). (hNS H4 (4b), 2026-12-08; G7 (A)) And raft's arm `νk.x` (the key pins it; the
caller takes `kp.νk.x` the vacancy's arm, which `newRaftNode`'s allocation gives the names at the flip). (d6 (C),
2026-12-08) And the payload's floors `γq`, `γpf`; (hNS H7, N4 T4 rev. 2, 2026-12-08) and the open's crashed-side
token name `γo` (allocated with the slot); (hNS H7, (d)+F1 amendment (α), 2026-12-09) and the WAL row's state ghost
`γw` (allocated with the slot); (hNS H7, (d)+F1 amendment (u)) and the backend file's one-shot `γk`; (hNS H7, T4 rev. 4)
and the data row's state ghost `γdr` (allocated with the slot). -/
def srvKPayEq (k kp : SrvKN GF) : Prop :=
  k.γ = kp.γ ∧ k.ρo = kp.ρo ∧ k.νk.sd = kp.νk.sd ∧ k.νk.x = kp.νk.x ∧ k.γd = kp.γd ∧ k.γm = kp.γm ∧ k.γc = kp.γc ∧ k.γi = kp.γi ∧
    k.γo = kp.γo ∧ k.h.toWalA = kp.h.toWalA ∧ k.γq = kp.γq ∧ k.γpf = kp.γpf ∧ k.γw = kp.γw ∧ k.γk = kp.γk ∧
    k.γdr = kp.γdr

end witness

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The mode of a first start's backend open** (the draft's F2), over the file `i0` the open names or creates: the
caller's payload `KB` (timeless), certificate `IC` saved at `gic`, and crashed-side token's name `γt`. -/
def srvFirstMd (KB : Data → Data → IProp GF) (hKB : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF)
    (gic gout γt gq : GName) (i0 : Fs.Ino) : BMode HasLC.hasLC GF :=
  .crash i0 KB IC Out gic gout γt gq rfl hKB

theorem srvFirstMd_tagOf (KB : Data → Data → IProp GF) (hKB : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName) (i0 : Fs.Ino) :
    (srvFirstMd KB hKB IC Out gic gout γt gq i0).tagOf = some i0 := rfl

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- (O1) **The slot's backend keep at the open**: at a witness agreeing with the caller's `kp`, the open's crash-mode
commit invariant over the file `k.i0` at the caller's mode, the token of its crashed side, a later credit and the name
`db` of the snapshot directory `k.J` (`bkImage.srvDbName`) are the slot's open backend keep `Kb k`. (dist/crash: `Kb :=
bkImage.KeepB L`, whose body this is, once its payload is `srvKBF`, whose fields `srvKPayEq` fixes.) (#92 landing 2b-1)
(#92 landing 2b-2 stage 1) With the opener's share of the current file at `k.i0` (`inoHold`, at the mode's token name
`gq`), which agrees the commit invariant's file with the name's at a crash. -/
def srvOpenKbLaw (Kb : SrvKN GF → IProp GF) (kp : SrvKN GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName) : IProp GF :=
  iprop(□ ∀ (k : SrvKN GF) (γB : BNames) (P : BParams) (W Pk : IProp GF),
    ⌜srvKPayEq k kp ∧ γB.db = k.γb⌝ -∗
    cmtInvKc γB P W Pk KB IC Out gic gout γt -∗ inoHold γB.db k.i0 gq k.i0 -∗ token γt -∗ £ 1 -∗
      bkImage.srvDbName k -∗ Kb k)

/-- (O2) **The keep across `wal.Create`'s handle**: the witness's WAL handle replaced by the created WAL's, over the
same area (`h.toWalA = k.h.toWalA`), with its cluster id, keeps the keep. (dist/crash: `KeepB` reads `k.h` only through
`srvDbName`'s `osSharedInv k.h.R`.) -/
def srvRehandleKbLaw (Kb : SrvKN GF → IProp GF) : IProp GF :=
  iprop(□ ∀ (k : SrvKN GF) (h : WalH GF) (cid : w64), ⌜h.toWalA = k.h.toWalA⌝ -∗
    Kb k -∗ Kb { k with h := h, cid := cid })

end laws

section pre
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (O3) **The payload at the open's data**: the open finds `CreateMetaBucket`'s data or none (`bkImage.bkPreImage`,
T1: `dbLeft … false` re-initialized or opened as is; in case (B) `db` is gone before the open, `bootstrap.go:93`), and
the caller's resource `Ki` (dist: `γi`'s pending half, T1's pre-image branch) gives the payload there. -/
def srvPreImgLaw (KB : Data → Data → IProp GF) (Ki : IProp GF) : IProp GF :=
  iprop(□ ∀ D : Data, ⌜bkImage.bkPreImage D⌝ -∗ Ki -∗ KB D D)

end pre

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap`'s contract at a first start over the generation's keep slot** (the file header; the target that H7
proves from `bootstrap`'s cores): `bootstrapContractF` with `wal.bootRes cfg` replaced by the leftovers and the slot,
the caller's witness, mode and laws added to the pre, and the slot's step to `.first false false true` in the post, at
the slot's generation `L`, extension instances `X`, phase name `γph`, crashed-side token name `γt0`, key `kr` and keeps
`KbL`/`KbcL` (`SrvCustody.gen`'s). (hNS H7, T1, 2026-12-08, coordinator-E #84 7503115653; ledger "hNS H7 T1") The
slot's generation `L` is the wp's own up to the Go context (as `NewServer.arm.law`'s instance `hG := ⟨G, atCtx L⟩`):
the contract moves the slot's phase, which opening the slot needs `notCrashed` of `L` for, and code has `notCrashed`
of its own generation only. -/
def bootstrapContractK (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt0 : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) : IProp GF :=
  letI := X.ext; letI := X.semOk; letI := X.has
  iprop(□ ∀ (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
      -- (d6 4a′) the caller's row indexed by the stored index (the boot backend's batch-lock resource carries it)
      (Q : backend.BNames → w64 → IProp GF)
      -- the snapshot directory's map, the caller's witness, the open's mode and the payload's initial resource
      (γd : GName) (kp : SrvKN GF) (KB : Data → Data → IProp GF) (hKB : ∀ Dl Dn, Timeless (KB Dl Dn))
      (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt gq : GName) (Ki : IProp GF),
    ⌜γ.snapLoc id = some γd ∧ (∀ k : SrvKN GF, srvKPayEq k kp → ∀ ph, kr ph k) ∧
      -- (hNS H7, T1) the slot is the code's generation's: `bootstrap` moves it (`srvKeepInv_acc` needs `notCrashed`
      -- of `L`); dist's instance `hG = ⟨G, atCtx L⟩` meets it by `rfl`
      hG.goose_localGS = { L with goose_go_local_context := hG.goose_localGS.goose_go_local_context } ∧
      -- (hNS H7, N4 T4 rev. 2) the open's crashed-side token is the slot's (the key's `γo`)
      γt = kp.γo ∧ gq = kp.γoq⌝ -∗
    -- (d6 4a′) the row moves up along the stored index (what the hooks need)
    ⌜bootQMono Q⌝ -∗
    ({{ R ∗ ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
        zapLoggerOk cfg.Logger' ∗
        (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
        ⌜EtcdVerifyOff (GF := GF)⌝ ∗
        bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
        -- in place of `wal.bootRes cfg`: the leftovers' callee side, the slot and code's half of its phase; (hNS H7 (p),
        -- coordinator-E #84 7542353326) the leftovers at the witness's WAL area
        wal.bootResLeftKA kp.h.toWalA cfg ∗
        srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init
          (KbL L) (KbcL L) kr γph γt0 L ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗
        -- (T2, T3; Q3) the witness's `γc`, pending (the slot's row holds it from the open on), and the payload's initial
        -- resource (dist: `γi`'s pending half)
        dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ Ki ∗
        -- (hNS H7, (d)+F1 amendment (u), coordinator-E #84 7543997377) the backend file's one-shot, pending; (T4 rev. 3,
        -- G-F2, #84 7547214090) code's half (the row's `dbKeepF` arm holds the other; the open's commit joins and shoots
        -- it at the open's inode)
        dghostVar kp.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
        -- (hNS H7, (d)+F1 amendment (α), coordinator-E #84 7542444690) code's half of the WAL row's state ghost
        (∃ (i : Nat) (o : Option WalDur), ghostVar kp.γw (1 : Qp).half (WalRowSt.own i o)) ∗
        -- (hNS H7, T4 rev. 4 (G-S7b, G-S13; G3), coordinator-E #84 7549400583, 7549709927) code's half of the data
        -- row's state ghost; (G-S7c (a), coordinator-E #84 7551321537) its snapshot claim has written only `.touch`
        (∃ x : Fs.Ino × DirCl × DataSub × bbolt.Data, ⌜dataJsTouchOnly x⌝ ∗ ghostVar kp.γdr (1 : Qp).half x) ∗
        -- (hNS H7, N4: `token γt`, F-N4-5 (a); allocated with the slot, N4 T4 rev. 2) the open's crashed-side token
        token γt ∗ token gq ∗
        -- the crash-mode open: the payload's step law, the saved certificate predicate, the certificate law at every
        -- inode the open names or creates
        kbStepI KB IC ∗ kbSyncI KB Out ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => IC p.1 p.2) ∗
        savedPredOwn gout DFrac.discard Out ∗
        □ (∀ i0 : Fs.Ino, bootIcLaw γ.cl (bootP (storage.openLimit cfg)) (srvFirstMd KB hKB IC Out gic gout γt gq i0) Q) ∗
        -- the caller's laws
        srvPreImgLaw KB Ki ∗ srvOpenLeftLaw KB kp.γc ∗ srvOpenKbLaw (KbL L) kp KB IC Out gic gout γt gq ∗
        srvRehandleKbLaw (KbL L) ∗
        srvTermPos γ.cl ∗
        -- (d6 4a′) the row at a first start's stored index `0`
        Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗ (∀ γB : backend.BNames, Q γB (W64 0)) }}
      (App (Val (@! bootstrap)) (Val #cfg))
    {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
        R ∗ ((⌜err ≠ GoInterface.nil⌝ ∗ ∃ ph, srvKeepPh γph (1 : Qp).half ph) ∨
          ⌜err = GoInterface.nil⌝ ∗ ∃ (k : SrvKN GF) (h : WalH GF),
            ⌜srvKPayEq k kp ∧ k.h = h ∧ srvKNOk γ id cfg.DataDir' k ∧ kr (.first false false true) k⌝ ∗
            -- the record at the open's crash-mode tag and the created WAL, its rows lent
            bootOkK cfg γ id ctxs N dir b (some k.i0) (Lk := Lk) (Ir := Ir) (hw := some h) (Q := Q) ∗
            -- the open's commit invariant at the caller's mode (the boot window's commits move its payload)
            (∃ (γB : BNames) (P : BParams) (W Pk : IProp GF),
              ⌜γB.db = k.γb⌝ ∗ cmtInvKc γB P W Pk KB IC Out gic gout γt) ∗
            -- (T2, Q3) `γc` shot at `wal.Create`'s step, recording the witness's open-fixed key
            dghostVar kp.γc DFrac.discard (some (srvOpenKey k)) ∗
            srvKeepPh γph (1 : Qp).half (.first false false true)) }}))

instance bootstrapContractK_persistent (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (γ : SrvRaft) (id : w64) (ctxs : List (List w8)) (N : Nat) (dir : w64 → List GoString)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt0 : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) :
    Persistent (bootstrapContractK (GF := GF) R cfg U γ id ctxs N dir X L γph γt0 kr KbL KbcL) := by
  unfold bootstrapContractK; infer_instance

/-! ### `bootOk` is `bootOkK … none` at the boot axioms' instances (coordinator-E #84 7469560227, Q2)

`bootOk` is generalized in place (`bootOk := bootOkK … none`): its meaning in the posts of the axioms that state it is
unchanged, by `rfl` at each one's instance. -/

/-- At `bootstrap.wp_proof_dist`'s post (`bootstrap.specDist`, `Spec/.../bootstrapDist.lean`). -/
example (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat) (b : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    bootOk (GF := GF) cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
        (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (Ir := Ir) =
      bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
        (bootGo.dir U cfg.InitialClusterToken') b none (Lk := Lk) (Ir := Ir) := rfl

/-- At `bootstrap.wp_proofOne`'s post (`bootstrap.specOne`, `Spec/.../bootstrapOne.lean`). -/
example (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat) (b : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    bootOk (GF := GF) cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
        (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (Ir := Ir) =
      bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
        (bootGo.dir U cfg.InitialClusterToken') b none (Lk := Lk) (Ir := Ir) := rfl

/-- At `bootstrap.wp_proofUnserved`'s post (`bootstrap.specUnserved`, `Spec/.../bootstrapUnserved.lean`). -/
example (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat) (b : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    bootOk (GF := GF) cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
        (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (Ir := Ir) =
      bootOkK cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
        (bootGo.dir U cfg.InitialClusterToken') b none (Lk := Lk) (Ir := Ir) := rfl

/-- At `bootstrapContract`'s and `bootstrapContractF`'s posts (generic; `BootDist`'s `bootPremiseDist` derives the
former from `bootstrap.wp_proof_dist`). -/
example (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64) (ctxs : List (List w8))
    (N : Nat) (dir : w64 → List GoString) (b : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    bootOk (GF := GF) cfg γ id ctxs N dir b (Lk := Lk) (Ir := Ir) =
      bootOkK cfg γ id ctxs N dir b none (Lk := Lk) (Ir := Ir) := rfl

end boot

end EtcdGrove
end Perennial
