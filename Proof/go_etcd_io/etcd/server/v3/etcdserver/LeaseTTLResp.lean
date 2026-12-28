/-
**The two sources of `leaseTimeToLive`'s response** (2026-12-28), each as its spec states it (`ttlRespOwn`): the primary's
(`ttlRespOwn_of_primary`, from `leaseTimeToLiveAsPrimary`'s post) and the one a follower decoded from the leader's
answer (`ttlRespOwn_of_dec`, from `leasehttp.TimeToLiveHTTP`'s). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What `leaseTimeToLive`'s response `w` owns**: its header, the header's and its own unknown fields, its slice of
keys, the keys frozen. -/
def ttlRespOwn (w : etcdserverpb.LeaseTimeToLiveResponse) : IProp GF :=
  iprop((∃ hv : etcdserverpb.ResponseHeader, w.Header' ↦ hv ∗
      ∃ uh : List w8, hv.unknownFields' ↦* uh ∗ ⌜ufWire EtcdPb.respHeaderSchema uh⌝) ∗
    (∃ u : List w8, w.unknownFields' ↦* u ∗ ⌜ufWire EtcdPb.leaseTTLRespSchema u⌝) ∗
    (∃ kbs : List GoSlice, w.Keys' ↦* kbs ∗
      [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦*□ k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝))

/-- Frozen keys shorter than `2 ^ 63 - 1`, one by one. -/
theorem keysFz_list : ∀ (kbs : List GoSlice) (kss : List (List w8)), (∀ k ∈ kss, k.length < 2 ^ 63 - 1) →
    EtcdPb.keysFz (GF := GF) kbs kss ⊢
      [∗list] kb ∈ kbs, ∃ k : List w8, kb ↦*□ k ∗ ⌜sint.Z kb.len < 2 ^ 63 - 1⌝
  | [], _ => by
    intro _
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | _ :: _, [] => by
    intro _
    unfold EtcdPb.keysFz
    iintro H
    ihave %h := BigSepL2.bigSepL2_length $$ H
    simp at h
  | kb :: kbs, k :: kss => by
    intro hk
    have ih := keysFz_list kbs kss (fun k' h' => hk k' (List.mem_cons_of_mem _ h'))
    unfold EtcdPb.keysFz at ih ⊢
    iintro H
    icases (BigSepL2.bigSepL2_cons (PROP := IProp GF)).1 $$ H with ⟨#Hk, Hr⟩
    ihave Hr := ih $$ Hr
    ihave %hl := ownSlice_len _ _ _ $$ Hk
    iapply BigSepL.bigSepL_cons.2
    iframe Hr
    iexists k
    iframe Hk
    ipureintro
    have h1 := hk k List.mem_cons_self
    have h2 := hl.1
    word

/-- A member of a list of naturals is at most its sum. -/
private theorem ttl_le_sum {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- A key within `ttlKeysSmall` is short. -/
theorem ttlKeysSmall_mem (kss : List (List w8)) (h : ttlKeysSmall kss) : ∀ k ∈ kss, k.length < 2 ^ 63 - 1 := by
  intro k hk
  have h1 : k.length + 16 ≤ ttlKeysLen kss := by
    unfold ttlKeysLen
    exact ttl_le_sum (List.mem_map.2 ⟨k, hk, rfl⟩)
  unfold ttlKeysSmall at h
  omega

/-- A key's record is within the encoding of the message that holds it. -/
theorem leaseIntRespSize_key (c : EtcdPb.LeaseIntRespC) (t : EtcdPb.LeaseTTLRespC) (ht : c.ttlResp = some t)
    (h : EtcdPb.leaseIntRespSize c < 2 ^ 63) : ∀ k ∈ t.keys, k.length < 2 ^ 63 - 1 := by
  intro k hk
  have h1 : EtcdPb.bytesRecSize k ≤ EtcdPb.bytesRepSize t.keys := by
    unfold EtcdPb.bytesRepSize
    exact ttl_le_sum (List.mem_map.2 ⟨k, hk, rfl⟩)
  unfold EtcdPb.bytesRecSize at h1
  unfold EtcdPb.leaseIntRespSize at h
  rw [ht] at h
  simp only [Option.map_some, EtcdPb.optLenSize] at h
  unfold EtcdPb.leaseTTLRespSize at h
  omega

/-- **The primary's response** (`leaseTimeToLiveAsPrimary`'s post), its keys frozen. -/
theorem ttlRespOwn_of_primary (x : etcdserverpb.LeaseTimeToLiveResponse) (E : CoPset) :
    (∃ hv : etcdserverpb.ResponseHeader, x.Header' ↦ hv ∗ hv.unknownFields' ↦* ([] : List w8)) ∗
      x.unknownFields' ↦* ([] : List w8) ∗
      (∃ (kbs : List GoSlice) (kss : List (List w8)), x.Keys' ↦* kbs ∗
        ([∗list] kb;k ∈ kbs;kss, kb ↦* k) ∗ ⌜ttlKeysSmall kss⌝) ⊢
      |={E}=> ttlRespOwn (GF := GF) x := by
  iintro ⟨⟨%hv, Hh, Huh⟩, Hu, ⟨%kbs, %kss, Hkbs, Hks, %Hsm⟩⟩
  imod leasehttp.keysOwn2_freeze E kbs kss $$ Hks with #Hkz
  imodintro
  unfold ttlRespOwn
  isplitl [Hh Huh]
  · iexists hv
    iframe Hh
    iexists []
    iframe Huh
    ipureintro; exact ufWire_nil _
  isplitl [Hu]
  · iexists []
    iframe Hu
    ipureintro; exact ufWire_nil _
  iexists kbs
  iframe Hkbs
  iapply keysFz_list kbs kss (ttlKeysSmall_mem kss Hsm)
  iexact Hkz

/-- **A decoded `LeaseTimeToLiveResponse`** with its header set, its keys short. -/
theorem ttlRespOwn_of_dec (p : Loc) (t : EtcdPb.LeaseTTLRespC) (h : EtcdPb.HdrC) (hh : t.header = some h)
    (hu : EtcdPb.leaseTTLRespUfValid t) (hk : ∀ k ∈ t.keys, k.length < 2 ^ 63 - 1) :
    EtcdPb.leaseTTLRespDecSt (GF := GF) p t ⊢
      ∃ w : etcdserverpb.LeaseTimeToLiveResponse, p ↦ w ∗ ⌜w.Header' ≠ null⌝ ∗ ⌜w.ID' = t.id⌝ ∗ ttlRespOwn w := by
  unfold EtcdPb.leaseTTLRespDecSt
  rw [hh]
  unfold EtcdPb.optHdrDec EtcdPb.hdrDecSt
  iintro ⟨%w, Hw, ⟨%hv, Hh, -, Huh, -⟩, %Hd, ⟨%ss, Hss, -, #Hks⟩, Hu, -⟩
  ihave ⟨Hh, %Hhn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hh
  iexists w
  iframe Hw
  isplitr
  · ipureintro; exact Hhn
  isplitr
  · ipureintro; exact Hd.1
  unfold ttlRespOwn
  isplitl [Hh Huh]
  · iexists hv
    iframe Hh
    iexists h.uf
    iframe Huh
    ipureintro; exact hu.2 h hh
  isplitl [Hu]
  · iexists t.uf
    iframe Hu
    ipureintro; exact hu.1
  iexists ss
  iframe Hss
  iapply keysFz_list ss t.keys hk
  iexact Hks

end defs

end EtcdGrove
end Perennial
