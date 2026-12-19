/- A stored compaction hash refers to a revision already visible in the
committed log, even if the notified history is one revision ahead. The
same compaction authority supplies the floor used by PeriodicCheck. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashAnswer
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StoredHash
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.BasicLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ReadCbC
import all Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.mvcc.api
open go_etcd_io.etcd.server.v3.storage.mvcc Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

@[no_expose] def compactFloor (γ : MvccName) (c : Int) : IProp GF :=
  api.crevAtLeast (γ : StoreNames).api c

instance compactFloor_persistent (γ : MvccName) (c : Int) :
    Persistent (compactFloor (GF := GF) γ c) := by unfold compactFloor; infer_instance

instance compactFloor_timeless (γ : MvccName) (c : Int) :
    Timeless (compactFloor (GF := GF) γ c) := by unfold compactFloor; infer_instance

theorem compactFloor_publish (γ : MvccName) (σ : MvccState) :
    mvccState (GF := GF) γ σ ⊢ mvccState γ σ ∗ compactFloor γ σ.crev := by
  unfold mvccState api.mvccStateI compactFloor api.crevAtLeast api.crevAuth
  iintro ⟨Ha, Hp, Hc, Hnl, %hr, #Hrc⟩
  ihave #Hlb := monoNatLbOwn_get _ _ _ $$ Hc
  iframe Ha Hp Hc Hnl Hrc Hlb
  ipureintro; exact hr

theorem compactFloor_sample (γ : MvccName) (σ : MvccState) (c : Int) :
    compactFloor (GF := GF) γ c ∗ mvccState γ σ ⊢ mvccState γ σ ∗ ⌜c ≤ σ.crev⌝ := by
  unfold mvccState api.mvccStateI compactFloor
  iintro ⟨#Hlb, Ha, Hp, Hc, Hnl, %hr, #Hrc⟩
  ihave %h := api.crevAtLeast_valid _ _ σ.crev c (api.reach_crev σ hr) $$ [$Hc $Hlb]
  iframe Ha Hp Hc Hnl Hrc
  ipureintro; exact ⟨hr, h⟩

theorem compact_lt_log {σ : MvccState} (hr : MvccReachable σ) :
    2 ≤ σ.log.length ∧ σ.crev < (σ.log.length : Int) := by
  induction hr with
  | start => simp [mvccStart]
  | notify σ p _ _ _ _ ih => exact ih
  | commit σ _ ih =>
    simp only [MvccState.commitPending, commitLog]
    split
    · exact ih
    · simp only [List.length_append, List.length_singleton]
      omega
  | compact σ r _ _ _ _ h ih =>
    simp only [MvccState.compactTo]
    unfold MvccState.rev at h
    omega

private theorem change_length_le {L : Log} {cs : List Change} (h : cs ∈ L) :
    cs.length ≤ logCh L := by
  unfold logCh
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- Compare the certified prefix and the current log through their common
extension. Either can be longer. The compaction bound keeps r in both. -/
theorem storedHash_state (γ : StoreNames) (kh : KeyValueHash) (σ : MvccState)
    (hrb : receiptBound GF ≤ 2 ^ 48) :
    storedHash γ.api kh ∗ mvccStateI γ.api σ ⊢
      mvccStateI γ.api σ ∗ ⌜LogB σ.log ∧ hashAtLog σ.log σ.crev kh⌝ := by
  unfold storedHash mvccStateI
  iintro ⟨⟨%L, #Hlb, #Hca, %hb, %hc, %hcr, %hl, %hd⟩, Ha, Hp, Hc, Hnl, %hr, #Hrc⟩
  ihave %hlt := preceipt_lt _ $$ Hrc
  ihave %hp := nlLb_valid _ 1 σ.notifiedLog L $$ [$Hnl $Hlb]
  ihave %hfloor := crevAtLeast_valid _ _ σ.crev _ (reach_crev σ hr) $$ [$Hc $Hca]
  isplitl [Ha Hp Hc Hnl]
  · iframe Ha Hp Hc Hnl Hrc
    ipureintro; exact hr
  ipureintro
  have hb' : LogB σ.log := by
    have := (reach_len σ hr).1
    refine ⟨by omega, fun cs hcs => ?_⟩
    have := change_length_le hcs
    omega
  have hs : σ.log <+: σ.notifiedLog := by
    unfold MvccState.notifiedLog
    split <;> simp
  have hcur := (compact_lt_log hr).2
  refine ⟨hb', hc, (Int.le_of_lt hcr), by omega, by omega, ?_⟩
  rw [hd]
  rcases List.prefix_or_prefix_of_prefix hp hs with ⟨D, hD⟩ | ⟨D, hD⟩
  · rw [← hD] at hb' ⊢
    exact (hashPrefix_holds L D _ _ hb' hc (Int.le_of_lt hcr) hl).symm
  · subst L
    exact hashPrefix_holds σ.log D _ _ hb hc (Int.le_of_lt hcr) (by omega)

theorem hashOk_state (kv : GoInterface) (γ : MvccName) (kh : KeyValueHash) (σ : MvccState) :
    isMvcc (GF := GF) kv γ ∗ hashOk γ kh ∗ mvccState γ σ ⊢
      mvccState γ σ ∗ ⌜LogB σ.log ∧ hashAtLog σ.log σ.crev kh⌝ := by
  unfold hashOk mvccState
  iintro ⟨Hmv, Hhash, Hstate⟩
  ihave %hrb := isMvcc_rb kv γ $$ Hmv
  iapply storedHash_state (γ : StoreNames) kh σ hrb $$ [$Hhash $Hstate]

/-- Both paths of HashByRev run the same atomic read on the store state. -/
def hashSampleAU (γ : StoreNames) (Q : MvccState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (σ : MvccState), mvccStateI γ.api σ }> @ ⊤ \ ↑mvccN, ∅
        <{ mvccStateI γ.api σ, COMM Q σ }>)

def hashSamplePost (Q : MvccState → IProp GF) (rev : w64)
    (h : KeyValueHash) (cur : w64) (err : GoInterface) : IProp GF :=
  iprop(∃ σ : MvccState, Q σ ∗
    ⌜(rev = W64 0 → err = GoInterface.nil) ∧
      (err = GoInterface.nil → hashAnswerAt σ.log σ.crev rev h cur)⌝)

/-- Validate a hit while the client's state and the lock slot agree. The
notified-prefix authority returns to the client before the lock opens. -/
theorem storedHash_readCb (γ : StoreNames) (Q : MvccState → IProp GF)
    (hrb : receiptBound GF ≤ 2 ^ 48) (h : KeyValueHash) :
    hashSampleAU γ Q ∗ storedHash γ.api h ⊢
      readCbC γ (fun L c => iprop(∃ σ : MvccState, Q σ ∗
        ⌜σ.log = L ∧ σ.crev = c ∧ LogB L ∧ hashAtLog L c h⌝)) := by
  unfold hashSampleAU
  iintro ⟨Hau, #Hhash⟩
  iunfold readCbC
  iintro %q %L %c HX
  iunfold slotX at HX
  iunfold revMuAbs at HX
  icases HX with ⟨Ha, Hc⟩
  ihave Hau := atomic_update_mask_weaken (Eo1 := ⊤ \ ↑mvccN) (Eo2 := ⊤)
    (fun _ _ => CoPset.mem_full) $$ Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%σ, Hσ, -, Hcommit⟩
  isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
  icases storedHash_state γ h σ hrb $$ [$Hhash $Hσ] with ⟨Hσ, %Hok⟩
  ihave %Hag : ⌜σ.log = L ∧ σ.crev = c⌝ $$ [Hσ Ha]
  · iunfold mvccStateI at Hσ
    icases Hσ with ⟨Ha', -⟩
    iapply absPart_agree $$ [$Ha' $Ha]
  imod Hcommit $$ Hσ with HQ
  imodintro
  isplitl [Ha Hc]
  · iunfold slotX; iunfold revMuAbs; iframe Ha Hc
  iexists σ
  iframe HQ
  ipureintro
  rw [← Hag.1, ← Hag.2]
  exact ⟨rfl, rfl, Hok⟩

end Perennial.EtcdGrove.mvcc.api

end
