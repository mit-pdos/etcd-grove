/-
**Step-0 probe (rpc-serve, 2026-12-12; not for landing)**: the peer-address exclusion of promote requests at the
mux. A candidate `raftProto` with one more pure request clause (`noPromote`: the path is not under the promote
handler's pattern), and the facts both ends need:

* consumer (the mux): `promoteRouteOk` at the candidate network, by `promoteRouteOk_of_excluded`, so the assembly
  needs no promote-handler spec (`hPro`);
* the protocol's obligations to the net library: `srvOk` (unchanged) and `namesOnlyOk` over a names-only request
  class narrowed by the same clause;
* producers: every request path etcd's peer clients send (pipeline, stream, snapshot, prober, `/leases`,
  `/leases/internal`, `/members`, `/version`, `/downgrade/enabled`, `/members/hashkv`) is outside the pattern, and
  the proved senders' `req` lemmas go through at the candidate.

I-N (the network's request knowledge). No trusted text changes here: the candidate is a new definition.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerAssembly
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVHandlerDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace PromoteProbe

open Iris Iris.BI Iris.ProofMode

/-- **A request outside the promote handler's subtree** (I-N; pure): its path does not start with
`/members/promote/`, so `ServeMux` never routes it to `newPeerMemberPromoteHandler`. -/
abbrev noPromote (R : http.HReq) : Prop := ¬ etcdhttp.promotePat <+: R.path

/-- The mux's match of the promote pattern is the prefix test. -/
theorem patMatches_promote (p : GoString) :
    http.patMatches etcdhttp.promotePat p = true ↔ etcdhttp.promotePat <+: p := by
  unfold http.patMatches
  rw [ite_cond_eq_true _ _ (by decide)]
  exact List.isPrefixOf_iff_prefix

/-- A path that is not under the pattern at its first 17 bytes. -/
theorem noPromote_of_path (R : http.HReq) (p : GoString) (hp : R.path = p)
    (h : (etcdhttp.promotePat.isPrefixOf p) = false) : noPromote R := by
  intro hpre
  rw [hp, ← List.isPrefixOf_iff_prefix] at hpre
  rw [hpre] at h
  cases h

/-- **The producers' paths** (I-N): none is under `/members/promote/`. -/
theorem noPromote_paths (R : http.HReq)
    (h : R.path = go!"/raft" ∨ R.path = snapPath ∨ R.path = probingPath ∨ R.path = go!"/leases" ∨
      R.path = leaseInternalPath ∨ R.path = membersPath ∨ R.path = etcdhttp.verPath ∨ R.path = dgPath ∨
      R.path = hkvPath) : noPromote R := by
  rcases h with h | h | h | h | h | h | h | h | h <;>
    exact noPromote_of_path R _ h (by decide)

/-- A stream's path is not under the pattern (`/raft/stream/...`). -/
theorem noPromote_stream (R : http.HReq) (h : streamPfx <+: R.path) : noPromote R := by
  intro hp
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := hp
  have h1 := congrArg (List.take 2) hs
  have h2 := congrArg (List.take 2) ht
  rw [← h2] at h1
  revert h1
  unfold streamPfx etcdhttp.promotePat
  simp (config := { decide := true })

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The candidate raft protocol** (I-N): `raftProto`'s, and no request under `/members/promote/`. -/
def raftProtoE (Rh : RaftHttp GF) : http.Proto GF where
  req R γk := iprop((raftProto Rh).req R γk ∗ ⌜noPromote R⌝)
  req_pers R γk := by infer_instance
  resp := (raftProto Rh).resp
  resp_pers := (raftProto Rh).resp_pers
  rhdr := (raftProto Rh).rhdr
  streamed := (raftProto Rh).streamed
  sreq := (raftProto Rh).sreq
  sreq_pers := (raftProto Rh).sreq_pers

/-- The candidate network. -/
def raftHttpNetE (Rh : RaftHttp GF) : http.HttpNet GF := ⟨fun _ => raftProtoE Rh⟩

/-- **The candidate names-only class** (I-N): `http.namesOnlyReq`, outside the promote subtree. -/
def namesOnlyReqE (R : http.HReq) : Prop := http.namesOnlyReq R ∧ noPromote R

/-- `namesOnlyOk` over the narrowed class. -/
def namesOnlyOkE (P : http.Proto GF) : Prop :=
  ∀ R, namesOnlyReqE R → ¬ P.streamed R ∧ ∀ γk, ⊢ P.req R γk

theorem raftProtoE_srvOk (Rh : RaftHttp GF) : (raftProtoE Rh).srvOk := raftProto_srvOk Rh

theorem raftProtoE_namesOnlyOk (Rh : RaftHttp GF) : namesOnlyOkE (raftProtoE Rh) := by
  intro R ⟨hR, hx⟩
  obtain ⟨hs, hq⟩ := raftProto_namesOnlyOk Rh R hR
  refine ⟨hs, fun γk => ?_⟩
  show ⊢ iprop((raftProto Rh).req R γk ∗ ⌜noPromote R⌝)
  iintro
  isplitl
  · iapply (hq γk)
  · ipureintro; exact hx

/-- **Consumer: the promote route at the candidate network**, with no statement of the promote handler. -/
theorem promoteRouteOk_raftE (Rh : RaftHttp GF) (a : GoString) (Rs : IProp GF) (lg : Loc) (si : GoInterface)
    (cl : Loc) : ⊢ etcdhttp.promoteRouteOk (raftHttpNetE Rh) a Rs lg si cl := by
  apply etcdhttp.promoteRouteOk_of_excluded
  intro R γk _ hm
  show iprop((raftProto Rh).req R γk ∗ ⌜noPromote R⌝) ⊢ False
  iintro ⟨-, %hx⟩
  exact absurd ((patMatches_promote R.path).1 hm) hx

/-- **Producers: the proved senders' `req` at the candidate** (pipeline, snapshot, stream). -/
theorem raftProtoE_req_of_pipe (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (h : R.meth = go!"POST") (hp : R.path = go!"/raft") :
    pipeReq Rh R γk ⊢ (raftProtoE Rh).req R γk := by
  show pipeReq Rh R γk ⊢ iprop((raftProto Rh).req R γk ∗ ⌜noPromote R⌝)
  iintro #Hp
  isplitl
  · iapply (raftProto_req_of_pipe Rh R γk h hp); iexact Hp
  · ipureintro; exact noPromote_paths R (Or.inl hp)

theorem raftProtoE_req_of_snap (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (h : R.meth = go!"POST") (hp : R.path = snapPath) :
    snapReq Rh R γk ⊢ (raftProtoE Rh).req R γk := by
  show snapReq Rh R γk ⊢ iprop((raftProto Rh).req R γk ∗ ⌜noPromote R⌝)
  iintro #Hs
  isplitl
  · iapply (raftProto_req_of_snap Rh R γk h hp); iexact Hs
  · ipureintro; exact noPromote_paths R (Or.inr (Or.inl hp))

theorem raftProtoE_req_of_stream (Rh : RaftHttp GF) (R : http.HReq) (γk : GName)
    (h : R.meth = go!"GET") (hp : streamPfx <+: R.path) :
    streamReq Rh R γk ⊢ (raftProtoE Rh).req R γk := by
  show streamReq Rh R γk ⊢ iprop((raftProto Rh).req R γk ∗ ⌜noPromote R⌝)
  iintro #Hs
  isplitl
  · iapply (raftProto_req_of_stream Rh R γk h hp); iexact Hs
  · ipureintro; exact noPromote_stream R hp

end defs

end PromoteProbe
end EtcdGrove
end Perennial

end
