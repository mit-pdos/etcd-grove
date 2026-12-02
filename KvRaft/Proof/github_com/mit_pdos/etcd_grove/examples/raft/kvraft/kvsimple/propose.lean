/- Lean-first (no Rocq counterpart).
`propose`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.propose
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Request
public import Perennial.Spec.math.rand.Intn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

theorem propose.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_Request : kvraft.Request.spec (GF := GF) (hG := hG)) :
    propose.spec (GF := GF) (hG := hG) := by
  intro γ cf d ls op pl γp Ψ Hpl
  wp_start as ⟨#Hc, #Hinv, #Hops, #Hop, #Hsp, Htok⟩
  iunfold isClient at Hc
  icases Hc with ⟨#Hsl, %Hls, #Hap, #Hg⟩
  iunfold raft_kvcheck.connGlobals at Hg
  icases Hg with ⟨%eof, %ed, %et, #Heof, #Hed, #Het⟩
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  ihave #Hkv : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  wp_auto_lc 2
  ihave HI : iprop(token γp.2 ∗ £ 1 ∗ £ 1) $$ [Htok Hlc1 Hlc2]
  · iframe Htok Hlc1 Hlc2
  wp_for HI
  try wp_auto
  wp_apply wp_Intn $$ [$Hrand] as %x %Hx
  · ipureintro; word
  try wp_auto
  rw [ite_eq_left Hx]
  have Hxl : sint.nat x < ls.length := by rw [Hlen.1]; word
  obtain ⟨a, Ha⟩ : ∃ a, ls[sint.nat x]? = some a := ⟨_, List.getElem?_eq_getElem Hxl⟩
  wp_apply wp_load_slice_index d.Replicas' _ _ _ a Hx.1 $$ [Hsl] as -
  · iframe Hsl; ipureintro; exact Ha
  iunfold raft_kvcheck.addrsProto at Hap
  ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun i a =>
      iprop(⌜addrOk a = true⌝ ∗ addrProto a (kvP (kvFacts γ cf) (W64 (i + 1)))
        (kvQ (kvFacts γ cf) (W64 (i + 1))))) Ha $$ Hap
  icases Ha with ⟨%Hok, #Hpa⟩
  have Hreq : (reqBytes (W8 1) (W64 300000000) pl).length < 2 ^ 63 := by
    simp [reqBytes, u64Le_length]; omega
  ihave #HT : ∀ cn, kvP (kvFacts γ cf) (W64 (sint.nat x + 1)) cn
      (helloClientB :: putB (reqBytes (W8 1) (W64 300000000) pl)) $$ []
  · iintro %cn
    iapply kvP_req (kvFacts γ cf) _ cn (W8 1) _ pl Hreq
    rw [reqOk_propose]
    simp only [kvFacts]
    iexists γp
    iexact Hop
  wp_apply wp_Request a (W8 1) (W64 300000000) op pl DFrac.discard
      (kvW (kvFacts γ cf) (W64 (sint.nat x + 1))) (kvR (kvFacts γ cf) (W64 (sint.nat x + 1)))
      iprop(True) eof ed et Hpl $$ [Hops] as %b %ok ⟨-, Hpost⟩
  · iframe Hops Heof Hed Het
    isplitr
    · ipureintro; exact Hok
    iapply kv_dial (kvFacts γ cf) _ a _ $$ Hpa HT
  icases Hpost with (⟨%Hok1, %b', %cn, %s, Hb', HW, HR⟩ | ⟨%Hok1, -⟩)
  · subst Hok1
    ihave %Hbl := ownSlice_len _ _ _ $$ Hb'
    iunfold kvW at HW
    iunfold kvR at HR
    ihave Ha := client_reply_L (kvFacts γ cf) (W64 (sint.nat x + 1)) cn (W8 1) _ pl b' Hreq
      (by have := Hbl.1; have := Hbl.2; word) $$ HW HR
    wp_auto_lc 1
    rw [ansOk_propose]
    imod lc_fupd_elim_later $$ Hlc1 Ha with #Ha
    simp only [kvFacts]
    icases HI with ⟨Htok, Hlc2, Hlc3⟩
    imod kd_collect γ _ γp Ψ b' ⊤ CoPset.subseteq_top $$ Hinv Hop Hsp Htok Ha with HQ
    imod lc_fupd_elim_later $$ Hlc2 HQ with HQ
    imod lc_fupd_elim_later $$ Hlc3 HQ with HQ
    wp_apply wp_bytes_to_string $$ Hb' with Hb'
    try wp_auto
    wp_for_post
    iapply HΦ
    iexact HQ
  · subst Hok1
    wp_auto
    wp_for_post
    iframe

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
