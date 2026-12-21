/-
Successful acquisition may create a key or reuse one. Retain the original
transaction's decision through the wait, even if the key is later deleted.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutex
public import Perennial.Proof.fmt.PrintDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-- The key both protocols form with `fmt.Sprintf("%s%x", pfx, int64(id))`. -/
def sessionKey (pfx : GoString) (id : w64) : GoString :=
  pfx ++ _root_.Perennial.fmt.hexPad 0 (sint.Z id)

/-- The one key that can have been created by a single put at revision c. -/
def soleCreation (key : GoString) (c : w64) (s : List EtcdKv) : Prop :=
  ∀ v ∈ s, v.createRev = c → v.key = key

section history
variable {GF : BundledGFunctors} [EM : EtcdModel GF]

/-- The state immediately after the acquisition transaction. A write creates
only this key at c and owns the token of that revision. A read can find a
pre-existing key, possibly created by a multi-key transaction. -/
def acquisitionState (pfx key : GoString) (c : w64) (fresh : Bool) : IProp GF :=
  iprop(∃ (r : w64) (s : List EtcdKv), □ etcdState r pfx s ∗ ⌜HasKeyAt key c s⌝ ∗
    (if fresh then ⌜r = c ∧ soleCreation key c s⌝ ∗ etcdRevToken c else True))

theorem acquisitionState_reuse (pfx key : GoString) (c r : w64) (s : List EtcdKv)
    (hk : HasKeyAt key c s) :
    □ etcdState (GF := GF) r pfx s ⊢ acquisitionState pfx key c false := by
  iintro #Hs
  unfold acquisitionState
  iexists r, s
  iframe Hs
  simp only [Bool.false_eq_true, ↓reduceIte]
  ipureintro; exact ⟨hk, trivial⟩

theorem acquisitionState_create (pfx key val : GoString) (id c : w64) (s : List EtcdKv)
    (hc : 0 < sint.Z c) (hk : HasKeyAt key c (putKv c key val id s)) :
    □ etcdState (GF := GF) (c - W64 1) pfx s ∗
      □ etcdState c pfx (putKv c key val id s) ∗ etcdRevToken c ⊢
      acquisitionState pfx key c true := by
  iintro ⟨#Hpre, #Hpost, Htok⟩
  ihave %Hrevs := etcdState_revs _ _ _ $$ Hpre
  unfold acquisitionState
  iexists c, putKv c key val id s
  simp only [↓reduceIte]
  iframe Hpost Htok
  ipureintro
  refine ⟨hk, trivial, ?_⟩
  intro v hv heq
  unfold putKv at hv
  rcases btInsert_mem hv with rfl | hv
  · split
    · rename_i w hw
      simpa using List.find?_some hw
    · rfl
  · have := Hrevs v hv
    rw [heq] at this
    word

/-- If one acquisition created its key, any acquisition with its creation
revision had to use that very key, even one that later reused the key. -/
theorem acquisitionState_same_key (pfx k₁ k₂ : GoString) (c : w64) (fresh₂ : Bool) :
    acquisitionState (GF := GF) pfx k₁ c true ∗ acquisitionState pfx k₂ c fresh₂ ⊢
      ⌜k₁ = k₂⌝ := by
  unfold acquisitionState
  simp only [↓reduceIte]
  iintro ⟨⟨%r₁, %s₁, #Hs₁, -, %H₁, -⟩, ⟨%r₂, %s₂, #Hs₂, %H₂, -⟩⟩
  obtain ⟨rfl, hsole⟩ := H₁
  ihave %Hrevs := etcdState_revs _ _ _ $$ Hs₂
  ihave %Hp := etcdState_create_persist r₂ r₁ pfx s₂ s₁ $$ [$Hs₂ $Hs₁]
  ipureintro
  obtain ⟨v, hv, hvk, hvc⟩ := H₂
  have := Hrevs v hv
  rw [hvc] at this
  obtain ⟨w, hw, hwk, hwc⟩ := Hp v hv (by rw [hvc]; omega) (by omega)
  exact (hsole w hw (hwc.trans hvc)).symm.trans (hwk.trans hvk)

end history

section client
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]

/-- The response's Succeeded bit records whether the initial comparison
created the session key. The revision c is the key's creation revision. -/
def acquisition (pfx key : GoString) (id c : w64) (resp : Loc) (fresh : Bool) : IProp GF :=
  iprop(⌜key = sessionKey pfx id⌝ ∗
    structFieldRef etcdserverpb.TxnResponse go!"Succeeded" resp ↦□ fresh ∗
    acquisitionState pfx key c fresh)

end client
end concurrency
end EtcdGrove
end Perennial
