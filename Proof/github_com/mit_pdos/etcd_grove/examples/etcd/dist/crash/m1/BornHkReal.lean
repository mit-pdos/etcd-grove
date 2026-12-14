/- Lean-first (no Rocq counterpart). I-L, I-B, I-F. **The born store's commit law at the server's real hook certificate**
(T3-open lead 7, 2026-12-13; W06's `hloan`, #92 7670811971: "data-r5 … deferring hooks certificate ownership to T3-open").

`SrvStore.install.law`'s commit conjunct, as data-r5 reshaped it (#92 7668588681, ledger (6) `7a1f999e354`), asks the
store for `kbIcMR … Hk` at every hook certificate `Hk` with `□ (∀ S, Hk S -∗ Hks γB S)`, `Hks` the store's choice. The
born store's law is codex-1's `cmtLastLawR_generation` at `generationHk` (the server's certificate `srvHk`, the
raft-term row `dsRt`, the rest image at index 0, and the store's own `batchGate`). Here the store's part leaves `Hks`:

* `batchGate` is the store's: at a snapshot install the born stage is closed (`bootClosed`, the restart store's `S`)
  or finalized, so `batchGate_closed`/`batchGate_finalize` give it at every data; `cmtLastLawR_bornClosed` takes it
  as `□ ∀ S, batchGate δ γB S` and needs only the server part `srvStoreHk` of the hook;
* the hook's retired arm (`openSeedHk = srvHk ∨ applyRetired`, `OpenSave.lean`'s finding) is discharged by codex-1's
  `writer_selected_commit` (the payload's share of the selected names, or the durable receipt `srvRetired`):
  `cmtLastLawR_bornReal` is the law at `Hk := srvStoreHk ∨ applyRetired`.

So `Hks γB := fun S => srvStoreHk … S ∨ applyRetired (γ.withPh (futPhys π0 γB))` is server vocabulary only: what the
hooks of the server that runs the install must certify. That is the hooks certificate; its open inputs are named in
`notes/STATUS.md` (T3-open lead 7): `srvHk` at the walk's link `srvLink` (the I-L fold, `lkCertW` at `srvLink`), and
`dsRt` (the saved raft term certified, keepfix (c) step 2: `srvCIP` carries no `srvRtCert`, and `ci_saveSpecC`'s
`hHk` sees only the stored index). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentSelected

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. **The server's part of the generation's hook certificate** (`generationHk` without the store's `batchGate`):
I-L's certificate of the data the hook leaves (`srvHk`), its raft-term row (`dsRt` at no provenance), and at stored
index 0 its rest image. What the server's hooks must certify for a born store's commit. -/
def srvStoreHk (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) : IProp GF :=
  iprop(srvHk γr k0 n0 P S ∗ dsRt γr.raft.raft.cl none S ∗
    ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝)

instance srvStoreHk_persistent (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) :
    Persistent (srvStoreHk (GF := GF) γr k0 n0 P S) := by
  unfold srvStoreHk; infer_instance

/-- A commit law holds at every hook certificate that gives the one it reads. -/
theorem cmtLastLawR_hk_wk (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (KB : Data → Data → IProp GF) (Hk Hk' Last : Data → IProp GF) :
    cmtLastLawR γ P W Pk Pr KB Hk Last ⊢ (□ ∀ S, Hk' S -∗ Hk S) -∗ cmtLastLawR γ P W Pk Pr KB Hk' Last := by
  iintro #HL #Hw
  iunfold cmtLastLawR at HL
  iunfold cmtLastLawR
  iintro !> %Dl %Dn %S %X HK Hlast Ho HPr #Hh
  iapply HL $$ %Dl %Dn %S %X HK Hlast Ho HPr []
  iintro !>
  iapply Hw $$ Hh

/-- I-F, I-L, I-B. **The born store's live law once its stage authorizes every batch** (`cmtLastLawR_generation` with
the store's `□ ∀ S, batchGate δ γB S`, which `batchGate_closed` gives at a closed boot and `batchGate_finalize` after
`Finalize`): the hook need certify only the server's part `srvStoreHk`. -/
theorem cmtLastLawR_bornClosed (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb δ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF) :
    srvRaftLogInv γr.raft ∗ □ (∀ S : Data, batchGate δ bk.γB S) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P iprop(Ir ∗ gatePin δ bk.γB γb)
          (fun i => iprop(Q i ∗ heldWriter γr π bk i)))) Pr
        (kbStageB c γc γb r) (srvStoreHk γr k0 (uint.nat π.m0.1) bk.P) (srvFloorLast π.q) := by
  iintro ⟨#HL, #Hg⟩
  ihave #Hlaw := cmtLastLawR_generation Hp Hr Hc γr k0 γ π bk Ir Q path hns hP hp c hc hpin γc γb δ r Pr $$ HL
  iapply (cmtLastLawR_hk_wk bk.γB bk.P (mvccW bk.gx) _ Pr (kbStageB c γc γb r)
    (generationHk δ bk.γB γr k0 (uint.nat π.m0.1) bk.P) (srvStoreHk γr k0 (uint.nat π.m0.1) bk.P)
    (srvFloorLast π.q)) $$ Hlaw
  iintro !> %S #Hs
  iunfold srvStoreHk at Hs
  icases Hs with ⟨#Hk, #Ht, %hi⟩
  ihave #HgS := Hg $$ %S
  iunfold generationHk
  iframe Hk HgS Ht
  ipureintro; exact hi

/-- I-F, I-L, I-B. **The born store's commit law at the server's real hook certificate** (`srvStoreHk ∨ applyRetired`,
the shape `hooksOk_server_futR` certifies: the link's certificate, or the generation retired): the law above lifted by
codex-1's `writer_selected_commit` (a retired hook needs the payload's share of the selected names, which excludes it,
or the payload's durable receipt `srvRetired ρ`). -/
theorem cmtLastLawR_bornReal (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb δ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF)
    (ρ : GName) (Lk : TLink GF) (q : Qp) :
    srvRaftLogInv γr.raft ∗ □ (∀ S : Data, batchGate δ bk.γB S) ∗
      inv applyN (consInv (γ.withPh π) TRow.triv Lk) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx)
        (batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P iprop(Ir ∗ gatePin δ bk.γB γb)
          (fun i => iprop(Q i ∗ heldWriter γr π bk i)))) Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨ ghostVar γ.cur q π ∗ kbStageB c γc γb r Dl Dn))
        (fun S => iprop(srvStoreHk γr k0 (uint.nat π.m0.1) bk.P S ∨ applyRetired (γ.withPh π)))
        (srvFloorLast π.q) := by
  have hcl : γr.raft.raft.cl = c.γ.cl := by rw [hc]
  have hB := cmtLastLawR_bornClosed Hp Hr Hc γr k0 γ π bk Ir Q path hns hP hp c hc hpin γc γb δ r Pr
  rw [hcl] at hB
  rw [hcl]
  iintro ⟨#HL, #Hg, #Hi⟩
  ihave #Hb := hB $$ [$HL $Hg]
  iapply (writer_selected_commit c γc γb ρ r γ π bk hP iprop(Ir ∗ gatePin δ bk.γB γb)
    (fun i => iprop(Q i ∗ heldWriter γr π bk i)) Pr (srvStoreHk γr k0 (uint.nat π.m0.1) bk.P) Lk q path hns)
  iframe Hi Hb

end Perennial.EtcdGrove.etcd_dist.Skel
