/- Proclaim uses the election name as its prefix. Leader appends a slash.
Compare the two observations in the same MVCC history. -/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvElection
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.releasecheck

open Iris Iris.BI Iris.ProofMode client concurrency mvcc txn

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- If Leader reports this Proclaim's key and modification revision, it
reports its value, even if other writes occurred between the two calls. -/
theorem proclaimed_value (γ : KMNames) (name key : GoString) (rev : w64)
    (val : GoString) (lease r : w64) (v : EtcdKv) (R : w64)
    (hk : v.key = key) (hm : v.modRev = r) :
    proclaimedAt (GF := GF) (EM := etcdModelOfKV γ) name key rev val lease r ∗
      leaderKvAt (EM := etcdModelOfKV γ) (name ++ go!"/") v R ⊢ ⌜v.value = val⌝ := by
  unfold proclaimedAt leaderKvAt
  rw [etcdModelOfKV_etcdState]
  iintro ⟨⟨%s0, %s, -, #Hs, %Hstep⟩, %t, #Ht, %Hlead⟩
  ihave ⟨%L, #HL, %hL⟩ := kmEtcdState_elim γ R (name ++ go!"/") t $$ Ht
  let u := underPfx name (stateAt L (sint.Z R).toNat)
  ihave Hu : kmEtcdState γ R name u $$ []
  · unfold kmEtcdState
    iexists L
    iframe HL
    ipureintro; exact ⟨hL.1, hL.2.1, rfl⟩
  ihave %Hdet := kmEtcdState_modrev_det γ R r name u s $$ [$Hu $Hs]
  ipureintro
  have hv : v ∈ u := by
    have hv := Hlead.1
    rw [hL.2.2] at hv
    obtain ⟨hv, hp⟩ := mem_underPfx.mp hv
    exact mem_underPfx.mpr ⟨hv, (List.prefix_append _ _).trans hp⟩
  obtain ⟨w, hw, hwk, hwm, hwv⟩ : ∃ w ∈ s, w.key = key ∧ w.modRev = r ∧ w.value = val := by
    rw [Hstep.2]
    unfold putKv
    cases hf : s0.find? (fun x => decide (x.key = key)) with
    | none => exact ⟨_, btInsert_self_mem _ _, rfl, rfl, rfl⟩
    | some x =>
      have hx : x.key = key := by simpa using List.find?_some hf
      exact ⟨_, btInsert_self_mem _ _, hx, rfl, rfl⟩
  rw [Hdet v hv w hw (hk.trans hwk.symm) (hm.trans hwm.symm)]
  exact hwv

end Perennial.EtcdGrove.releasecheck
