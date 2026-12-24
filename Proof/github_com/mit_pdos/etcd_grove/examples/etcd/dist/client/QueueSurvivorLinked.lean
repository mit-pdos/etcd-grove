/- Two prefix reads bracket a successful Queue.Dequeue. A record from
the first read that survives the second bounds the item claimed between
them, even when other clients also write under this prefix. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueCalls
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode mvcc txn client

variable {GF : BundledGFunctors}

/-- A survivor is present at the selection, at the claim and everywhere
in between. This rules out waiting for a watch event, since that path
requires every item seen by the selection to have disappeared. -/
theorem queueSelection_survivor [EM : EtcdModel GF]
    (kp : GoString) (R d F : w64) (s t : List EtcdKv) (it w : EtcdKv)
    (hw : w ∈ t) (hp : kp <+: w.key) (hm : sint.Z w.modRev ≤ sint.Z R)
    (hf : sint.Z d ≤ sint.Z F) :
    □ etcdState R kp s ∗ □ etcdState F kp t ∗
      queueSelection (GF := GF) kp R it d ∗ revKeyDeleted kp it.key it.modRev d ⊢
      ⌜it ∈ s ∧ w ∈ s ∧ it.key ≠ w.key ∧ modRevLe it w⌝ := by
  unfold queueSelection revKeyDeleted
  iintro ⟨#Hs, #Ht, ⟨%a, %u, -, #Hu, %Ha, Hsel⟩, %_, %v, -, #Hv, %Hd⟩
  ihave %Htu := etcdState_modrev_persist F a kp t u $$ [$Ht $Hu]
  have hwu : w ∈ u := Htu w hw (by omega) (by omega)
  icases Hsel with (%Hfirst | ⟨-, #Hgone⟩)
  · ihave %Hus := etcdState_modrev_persist a R kp u s $$ [$Hu $Hs]
    ihave %Htv := etcdState_modrev_persist F d kp t v $$ [$Ht $Hv]
    ipureintro
    have hle := Hfirst.2 w hwu hp
    have hne := Hd.2.2 w (Htv w hw (by omega) hf)
    exact ⟨Hus it Hfirst.1 (Int.le_trans hle hm) Ha.1, Hus w hwu hm Ha.1, Ne.symm hne, hle⟩
  have hw' : w ∈ u ∧ kp <+: w.key := ⟨hwu, hp⟩
  ihave ⟨%b, -, #Hg, %Hbounds⟩ := Hgone $$ %w %hw'
  iunfold revKeyGone at Hg
  icases Hg with ⟨%z, #Hz, %Hbad⟩
  ihave %Htz := etcdState_modrev_persist F b kp t z $$ [$Ht $Hz]
  exfalso
  exact Hbad w (Htz w hw (by omega) (by omega)) rfl rfl

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- With two records before Dequeue, a surviving record whose mod revision
is at most the first read's revision determines the claimed record. The
two cases allow either key ordering and ties in the mod revisions. -/
theorem queueSurvivor_two (γ : KMNames) (kp : GoString) (R d F : w64)
    (x y it w : EtcdKv) (hm : sint.Z w.modRev ≤ sint.Z R) (hf : sint.Z d ≤ sint.Z F) :
    □ etcdState (self := etcdModelOfKV (GF := GF) γ) R kp [x, y] ∗
      □ etcdState (self := etcdModelOfKV γ) F kp [w] ∗
      queueSelection (EM := etcdModelOfKV γ) kp R it d ∗
      dequeuedAt (EM := etcdModelOfKV γ) kp kp it d ⊢
      ⌜(it = x ∧ w = y ∧ sint.Z x.modRev ≤ sint.Z y.modRev) ∨
        (it = y ∧ w = x ∧ sint.Z y.modRev ≤ sint.Z x.modRev)⌝ := by
  unfold dequeuedAt
  iintro ⟨#Hs, #Ht, #Hsel, #Hdel, -⟩
  ihave ⟨%L, -, %hL⟩ := kmEtcdState_elim γ F kp [w] $$ Ht
  have hp : kp <+: w.key := by
    have hw : w ∈ [w] := List.mem_cons_self
    rw [hL.2.2] at hw
    exact (mem_underPfx.mp hw).2
  ihave %H := queueSelection_survivor (EM := etcdModelOfKV γ)
    kp R d F [x, y] [w] it w List.mem_cons_self hp hm hf $$ [$Hs $Ht $Hsel $Hdel]
  ipureintro
  obtain ⟨hi, hw, hne, hle⟩ := H
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hw
  rcases hi with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl hne
  · exact .inl ⟨rfl, rfl, hle⟩
  · exact .inr ⟨rfl, rfl, hle⟩
  · exact absurd rfl hne

end Perennial.EtcdGrove.recipes
