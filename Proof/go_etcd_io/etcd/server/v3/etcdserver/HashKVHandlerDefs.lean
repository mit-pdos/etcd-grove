/-
**The peer handler `/members/hashkv`'s vocabulary** (#85 hashkv3, 2026-12-05, for
`etcdhttp.newPeerHandler`): what `hashKVHandler` (`corrupt.go:511-581`) needs of its server and of
the address's protocol. No trusted text: definitions and proved lemmas.

* `hkvPath`: `PeerHashKVPath`'s value.
* `hkvProtoOk P`: what the handler writes at `/members/hashkv`, `405` (`Allow`), `400` (a bad path, a
  body read error, an unmarshal error, a `HashByRev` error), `412` (a cluster-id mismatch), `200`
  (`X-Etcd-Cluster-ID`, `Content-Type`), and that the protocol does not stream a request's body there.
  No `500`: the handler's `500` answers a `json.Marshal` error, and `json.Marshal` of a
  `*HashKVResponse` returns none (`MarshalHashKVResponsePtr.spec`). `hkvProtoOk_raft`: the raft member's
  protocol (`raftProto`) admits it when its network claims nothing of a `200` there (`γn.hkv` trivial).
* `hkvSrvOk s γ`, `hkvHandlerOk s γ h`: the server's fields the handler reads (its cluster and its
  KV, an mvcc store of names `γ`), and the handler `h` of the server `s`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The hashKV handler's path (`PeerHashKVPath`'s value, `corrupt.go:511`). -/
def hkvPath : GoString := go!"/members/hashkv"

/-- **What the hashKV handler writes** (`hashKVHandler.ServeHTTP`) at its path, and its body there
not streamed (see the file header). -/
def hkvProtoOk (P : http.Proto GF) : Prop :=
  protoAdmitsAt P hkvPath [W64 405, W64 400, W64 412, W64 200]
    [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"] ∧
  ∀ R : http.HReq, R.path = hkvPath → ¬ P.streamed R

/-- **The server's fields the hashKV handler reads** (persistent): its cluster `cl` (read-only, its
id `cid`: `ID()` reads only it) and its KV `kv` (read-only), an mvcc store of names `γ`
(`mvcc.api.isMvcc`, boxed: its persistence is mvcc's `persistent.law`). -/
def hkvSrvOk (s : Loc) (γ : mvcc.api.MvccName) : IProp GF :=
  iprop(∃ (cl : Loc) (cid : w64) (kv : GoInterface),
    srvClusterAddr s ↦□ cl ∗ membership.clusterCid cl cid ∗
    srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv γ)

instance hkvSrvOk_persistent (s : Loc) (γ : mvcc.api.MvccName) :
    Persistent (hkvSrvOk (GF := GF) s γ) := by
  unfold hkvSrvOk; infer_instance

/-- **A hashKV handler `h` of the server `s`** (persistent; what `s.HashKVHandler()` builds):
read-only, its `server` `s` and its `lg` a zap logger. -/
def hkvHandlerOk (s : Loc) (γ : mvcc.api.MvccName) (h : Loc) : IProp GF :=
  iprop(∃ hv : hashKVHandler, h ↦□ hv ∗ ⌜hv.server' = s⌝ ∗ zapLoggerOk hv.lg' ∗ hkvSrvOk s γ)

instance hkvHandlerOk_persistent (s : Loc) (γ : mvcc.api.MvccName) (h : Loc) :
    Persistent (hkvHandlerOk (GF := GF) s γ h) := by
  unfold hkvHandlerOk; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The hashKV handler's path is the raft protocol's (`raftHkvPath`). -/
theorem hkvPath_eq_raft : hkvPath = raftHkvPath := rfl

/-- **An answer at `hkvPath` of a status other than `403`, `410`** is in the raft member's protocol, given the
network's `hkv` claim of its body when it is a `200` (#99, helper "http", 2026-12-19): `hkvPath` is neither `/raft`,
the snapshot path, `/members`, `/leases/internal`, nor under the stream prefix. -/
theorem raftProto_resp_hkvAt (Rh : RaftHttp GF) (R : http.HReq) (γk : GName) (st : w64) (w : List w8)
    (hp : R.path = hkvPath) (h403 : st ≠ W64 403) (h410 : st ≠ W64 410) :
    (⌜st = W64 200⌝ → □ Rh.γn.hkv R w) ⊢ (raftProto Rh).resp R γk st w := by
  show iprop(⌜st = W64 200⌝ → □ Rh.γn.hkv R w) ⊢ iprop(⌜raftRespOk R st w⌝ ∗
    (⌜R.meth = go!"GET" ∧ streamPfx <+: R.path⌝ → streamResp Rh R γk st w) ∗
    (⌜R.path = raftHkvPath ∧ st = W64 200⌝ → □ Rh.γn.hkv R w))
  iintro #Hk
  isplitr
  · ipureintro
    refine ⟨fun _ => h403, h410, fun hm => ?_, fun hm => ?_⟩
    · exfalso
      have h2 := hm.2
      rw [hp] at h2
      revert h2; unfold membersPath hkvPath; decide
    · exfalso
      have h2 := hm.2.1
      rw [hp] at h2
      revert h2; unfold leaseInternalPath hkvPath; decide
  isplitr
  · iintro %h
    exfalso
    have h2 := h.2
    rw [hp] at h2
    revert h2; unfold streamPfx hkvPath; decide
  · iintro %h
    iapply Hk
    ipureintro; exact h.2

/-- **The raft member's protocol admits the hashKV handler's answers** when the network claims nothing of a
`200` there (`γn.hkv` trivial, as `netNames_alloc`'s; #99, 2026-12-19: was of every network, before `raftProto`
carried the `hkv` clause): at `hkvPath` every status but `403`, `410` is admitted, no request is streamed, and the
handler's headers carry no `X-Server-Version` (`verHdrOk`). A network whose `hkv` is the cluster's answer contract
admits the handler's content answers instead (`hkvProtoOkC_raft`). -/
theorem hkvProtoOk_raft (Rh : RaftHttp GF) (htriv : ∀ R w, ⊢ Rh.γn.hkv R w) : hkvProtoOk (raftProto Rh) := by
  refine ⟨⟨fun R γk st w hp hst => ?_, fun R hs hp hk => ?_⟩, fun R hp hs => ?_⟩
  · have h403 : st ≠ W64 403 := by
      intro h; subst h; simp at hst
    have h410 : st ≠ W64 410 := by
      intro h; subst h; simp at hst
    iapply (raftProto_resp_hkvAt Rh R γk st w hp h403 h410)
    iintro %_ !>
    iapply (htriv R w)
  · show verHdrOk hs
    left
    apply hdrGet_absent
    intro kv hkv heq
    have h1 := hk kv hkv
    rw [heq] at h1
    revert h1; decide
  · have h2 := (show snapStreamed R from hs).2.1
    rw [hp] at h2
    revert h2; unfold snapPath hkvPath; decide

/-- A pair of the headers after `Set` was there before, or is the one set. -/
theorem hkv_mem_hdrSet (hs : List (GoString × GoString)) (k v : GoString) (kv : GoString × GoString)
    (h : kv ∈ http.hdrSet hs k v) : kv ∈ hs ∨ kv = (http.canonKey k, v) := by
  unfold http.hdrSet at h
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.mem_filter.1 h).1
  · exact Or.inr (List.mem_singleton.1 h)

/-- **The hashKV handler's `200` headers** (`X-Etcd-Cluster-ID`, then `Content-Type`) are of its
keys. -/
theorem hkv_keys_ok (cs : GoString) :
    ∀ kv ∈ http.hdrSet (http.hdrSet [] go!"X-Etcd-Cluster-ID" cs) go!"Content-Type"
        go!"application/json",
      kv.1 ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"].map http.canonKey := by
  intro kv hkv
  rcases hkv_mem_hdrSet _ _ _ _ hkv with hkv | hkv
  · rcases hkv_mem_hdrSet _ _ _ _ hkv with hkv | hkv
    · cases hkv
    · subst hkv
      exact List.mem_map_of_mem (f := http.canonKey)
        (show go!"X-Etcd-Cluster-ID" ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"] by decide)
  · subst hkv
    exact List.mem_map_of_mem (f := http.canonKey)
      (show go!"Content-Type" ∈ [go!"Allow", go!"X-Etcd-Cluster-ID", go!"Content-Type"] by decide)

/-- **A request the mux routes to `hkvPath` is to `hkvPath`** (an exact pattern: no trailing `/`). -/
theorem hkvPath_of_muxRoute (pats : List GoString) (R : http.HReq)
    (h : http.muxRoute pats R = some hkvPath) : R.path = hkvPath := by
  have hm := route_matches pats R.path hkvPath (http.route_of_muxRoute h)
  unfold http.patMatches at hm
  have hl : hkvPath.getLast? ≠ some (W8 47) := by unfold hkvPath; decide
  simp only [hl, ite_false] at hm
  exact (beq_iff_eq.1 hm).symm

end lemmas

end EtcdGrove
end Perennial
