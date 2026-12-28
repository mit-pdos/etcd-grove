/-
At each tick the peer prober uses the pinned index into the URLs extended
by /raft/probing. The address and proxy facts come from addPeerToProber's
caller. They must survive failover and are independent of URL syntax.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode

theorem probing.probeURL (s : GoString) (hs : types.plainPeerURL s) :
    s ++ go!"/raft/probing" = go!"http://" ++ s.drop 7 ++ go!"/raft/probing" ∧
    http.urlHostOk (s.drop 7) ∧
    http.namesOnlyReq (http.getReq (s.drop 7) go!"/raft/probing") := by
  refine ⟨?_, hs.2, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hs.1
    rw [← ht]; simp
  · simp [http.getReq]
  · intro h; exact absurd h.1 (by simp only [http.getReq]; decide)
  · simp only [http.getReq]; decide

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The current addPeerToProber premise supplies the protocol of the
exact host selected for RoundTrip. The request can be sent with a fixed
body under that protocol for any fresh ticket. -/
theorem probing.probeAddr (ss : List GoString) (i : Nat) (u : GoString)
    (hplain : ∀ s ∈ ss, types.plainPeerURL s) (hi : ss[i]? = some u) :
    (□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF),
      ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P) ⊢
    iprop(∃ P : http.Proto GF, http.httpProtoAt (u.drop 7) P ∗
      ⌜(ss.map fun s => s ++ go!"/raft/probing")[i]? =
         some (go!"http://" ++ u.drop 7 ++ go!"/raft/probing") ∧
        http.urlHostOk (u.drop 7) ∧
        ¬ P.streamed (http.getReq (u.drop 7) go!"/raft/probing")⌝ ∗
      □ ∀ γk, P.req (http.getReq (u.drop 7) go!"/raft/probing") γk) := by
  have hu := List.mem_of_getElem? hi
  obtain ⟨heq, hhost, hn⟩ := probing.probeURL u (hplain u hu)
  iintro #Haddrs
  ihave ⟨%a, %P, %ha, #Hpa⟩ := Haddrs $$ %u %hu
  have hd : u.drop 7 = a := by rw [ha]; simp
  ihave #Hpa' := Hpa
  iunfold http.httpProtoAt at Hpa'
  icases Hpa' with ⟨#Hg, -⟩
  iunfold http.httpProtoAtG at Hg
  icases Hg with ⟨%Hok, -⟩
  obtain ⟨hfixed, hreq⟩ := Hok.2 _ hn
  iexists P
  isplitr
  · rw [hd]; iexact Hpa
  isplitr
  · ipureintro
    refine ⟨?_, hhost, hfixed⟩
    rw [List.getElem?_map, hi, ← heq]
    rfl
  iintro !> %γk
  iapply hreq γk

end proof
end Perennial.EtcdGrove
