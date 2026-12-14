/- I-L, I-B, I-F. The fixed generation of a batch lock. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentHeld
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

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


/-- I-F. The immutable link stored in Ir. The backend half of the
pair names exactly the keys used by the batch lock. -/
def gatePin (δ : GName) (γB : BNames) (γb : GName) : IProp GF :=
  Robust.dataPin δ (γB.hkd, γb)

instance gatePin_persistent (δ : GName) (γB : BNames) (γb : GName) :
    Persistent (gatePin (GF := GF) δ γB γb) := by
  unfold gatePin Robust.dataPin; infer_instance

instance gatePin_timeless (δ : GName) (γB : BNames) (γb : GName) :
    Timeless (gatePin (GF := GF) δ γB γb) := by
  unfold gatePin Robust.dataPin; infer_instance

/-- I-F. The batch carries the gate at the lock's fixed generation.
Only the opening and finalization need to know the stage name. -/
def batchGate (δ : GName) (γB : BNames) (S : Data) : IProp GF :=
  iprop(∃ b : GName, gatePin δ γB b ∗ writeGate b S)

instance batchGate_persistent (δ : GName) (γB : BNames) (S : Data) :
    Persistent (batchGate (GF := GF) δ γB S) := by
  unfold batchGate; infer_instance

/-- I-F. Seed directly from the actual open pair before publishing
the backend. Neither the cap nor the private lock floor is the stage. -/
theorem batchGate_open (c : DataNU) (γc γb : GName) (r : Option Nat) (Dl D : Data) (γB : BNames) :
    kbStageB (GF := GF) c γc γb r Dl D ⊢ |==>
      (kbStageB c γc γb r Dl D ∗ ∃ δ : GName, gatePin δ γB γb ∗ batchGate δ γB D) := by
  iintro HK
  icases writeGate_open c γc γb r Dl D $$ HK with ⟨HK, #Hg⟩
  imod dataPin_allocB (GF := GF) (γB.hkd, γb) with ⟨%δ, #Hp⟩
  imodintro
  iframe HK
  iexists δ
  iunfold batchGate
  isplitr
  · iunfold gatePin; iexact Hp
  iexists γb
  iunfold gatePin
  iframe Hp Hg

/-- I-F. Creating Meta preserves the only pre-Finalize shape. -/
theorem batchGate_createMeta (δ : GName) (γB : BNames) (st : BSess) :
    batchGate (GF := GF) δ γB st.S ⊢ batchGate δ γB (st.create mvcc.metaBI).S := by
  unfold batchGate
  iintro ⟨%b, #Hp, #Hg⟩
  iexists b
  iframe Hp
  iapply writeGate_createMeta b st $$ Hg

/-- I-F. Finalization authorizes every later full batch with one
persistent fact. It leaves the store representation intact. -/
theorem batchGate_finalize (δ : GName) (γB : BNames) (γpf γb : GName) (n : Nat) (hn : 2 ≤ n) :
    gatePin (GF := GF) δ γB γb ∗ preFinB γpf γb n ⊢
      preFinB γpf γb n ∗ □ (∀ S : Data, batchGate δ γB S) := by
  iintro ⟨#Hp, Hf⟩
  iunfold preFinB at Hf
  icases Hf with (⟨Ht, #Hl⟩ | %h)
  · isplitl
    · iunfold preFinB; ileft; iframe Ht Hl
    iintro !> %S
    iunfold batchGate
    iexists γb
    iframe Hp
    iunfold writeGate
    iright; iapply monoNatLbOwn_le 1 (by decide : 1 ≤ 2) $$ Hl
  · exact False.elim (Nat.not_lt.mpr hn h)

/-- I-F. An already closed boot also authorizes every subsequent batch. -/
theorem batchGate_closed (δ : GName) (γB : BNames) (b : GName) :
    gatePin (GF := GF) δ γB b ∗ bootClosed b ⊢ □ (∀ S : Data, batchGate δ γB S) := by
  iintro ⟨#Hp, #Hc⟩ !> %S
  iunfold batchGate
  iexists b
  iframe Hp
  iapply writeGate_closed b S $$ Hc

/-- I-F. The gate can be read at only the stage pinned in Ir. -/
theorem batchGate_at (δ : GName) (γB : BNames) (b : GName) (S : Data) :
    gatePin (GF := GF) δ γB b ∗ batchGate δ γB S ⊢ writeGate b S := by
  unfold batchGate gatePin
  iintro ⟨#Hp, %b', #Hp', #Hg⟩
  ihave %he := dataPin_agreeB δ (γB.hkd, b) (γB.hkd, b') $$ Hp Hp'
  rw [(Prod.mk.inj he).2]
  iexact Hg

/-- I-F. Read the fixed generation directly from the lock in the
backend's observation. Ir is retained through the update. -/
theorem obsInX_gatePin (δ γb : GName) (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys)
    (γB : BNames) (P : BParams) (W Ir : IProp GF) (Q : w64 → IProp GF) (S : Data) (X : VData) :
    let O := obsInX γB P W (batchLockInv (γ.withPh π)
      (metaTMR cl π γB P iprop(Ir ∗ gatePin δ γB γb) Q)) S X
    O ⊢ gatePin δ γB γb ∗ O := by
  dsimp only
  apply persistent_entails_right
  iintro Ho
  iunfold obsInX at Ho
  icases Ho with ⟨-, HPk, -⟩
  iunfold batchLockInv at HPk
  icases HPk with ⟨%mm, -, HTM, -⟩
  rw [metaTMR_unfold]
  icases HTM with ⟨-, ⟨-, #Hp⟩, -⟩
  iexact Hp

/-- I-F, I-L. The hook mentions the generation handle, without a
separate stage hypothesis for each writer. -/
def generationHk (δ : GName) (γB : BNames) (γr : ReadNames) (k0 n0 : Nat) (P : BParams) (S : Data) :
    IProp GF :=
  iprop(srvHk γr k0 n0 P S ∗ batchGate δ γB S ∗ dsRt γr.raft.raft.cl none S ∗
    ⌜uint.nat (metaIdx S) = 0 → restImgI γr k0 [] S⌝)

/-- I-F, I-L, I-B. The live law using the fixed generation from Ir. -/
theorem cmtLastLawR_generation (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (Hc : mvccImage_commitE.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal)
    (Ir : IProp GF) (Q : w64 → IProp GF) (path : GoString) (hns : bk.γB.db.ns = dbNs path)
    (hP : ciKeys bk.P) (hp : ∀ b ∈ mvcc.restBuckets, bk.P.RB b = true)
    (c : DataNU) (hc : γr.raft = ⟨c.γ, [], W64 0⟩) (hpin : kvPin c.γ γr.kv)
    (γc γb δ : GName) (r : Option Nat) (Pr : GMap GoString BktData → IProp GF) :
    let L := fun T => batchLockInv (γ.withPh π) (metaTMR γr.raft.raft.cl π bk.γB bk.P iprop(Ir ∗ gatePin δ bk.γB γb) T)
    let R := heldWriter γr π bk
    srvRaftLogInv γr.raft ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) (L (fun i => iprop(Q i ∗ R i))) Pr
        (kbStageB c γc γb r) (generationHk δ bk.γB γr k0 (uint.nat π.m0.1) bk.P) (srvFloorLast π.q) := by
  intro L R
  iintro #HL
  ihave #Hlaw := cmtLastLawR_registered Hp Hr Hc γr k0 γ π bk iprop(Ir ∗ gatePin δ bk.γB γb)
    Q path hns hP hp c hc hpin γc γb r Pr $$ HL
  iunfold cmtLastLawR at Hlaw
  iunfold cmtLastLawR
  iintro !> %Dl %Dn %S %X HK Hlast Ho HPr #Hhk
  icases obsInX_gatePin δ γb γr.raft.raft.cl γ π bk.γB bk.P (mvccW bk.gx) Ir
    (fun i => iprop(Q i ∗ R i)) S X $$ Ho with ⟨#Hp, Ho⟩
  iunfold generationHk at Hhk
  icases Hhk with ⟨#Hk, #Hg, #Ht, %hi⟩
  ihave #Hgate := batchGate_at δ bk.γB γb S $$ [$Hp $Hg]
  iapply Hlaw $$ %Dl %Dn %S %X HK Hlast Ho HPr []
  iintro !>
  iunfold registeredHk
  iunfold stageHk
  iframe Hk Hgate Ht
  ipureintro; exact hi

end Perennial.EtcdGrove.etcd_dist.Skel
