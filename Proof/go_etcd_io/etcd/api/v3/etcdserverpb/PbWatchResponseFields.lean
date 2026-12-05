/-
**A frozen `etcdserverpb.WatchResponse`'s fields** (#37 E2, for grpc's Watch S-B, #81 7432493365; 2026-12-05):
`watchRespRoC_fields`, what a holder of a frozen reply reads of it (the send loop's `Created`, `Canceled`,
`WatchId`, `len(Events)`), and its frozen header and events, so that no client unfolds `watchRespRoC`. In a module
of its own, so that `PbWatchResponse.lean`'s importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A frozen `WatchResponse`'s fields** (#37 E2): not nil, its visible fields read-only at `c`'s, its events
slice read-only with as many pointers as `c` has events; its header frozen or nil (`optHdr`: `hdrRoC`, whose fields
`hdrRoC_fields` gives) and each event frozen (`eventRoC`, whose fields `eventRoC_fields` gives). -/
theorem watchRespRoC_fields (l : Loc) (c : WatchRespC) :
    watchRespRoC (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ (ph : Loc) (ss : GoSlice) (ps : List Loc),
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦□ ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦□ c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦□ c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦□ c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦□ c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦□ c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦□ c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦□ ss ∗ ss ↦*□ ps ∗ ⌜ps.length = c.events.length⌝ ∗
      optHdr ph c.header ∗ [∗list] p;e ∈ ps;c.events, eventRoC p e := by
  unfold watchRespRoC watchRespSubs
  iintro #H
  icases H with ⟨%Hl, ⟨%ph, %ss, %ps, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #Hh, #Hk⟩, -, -⟩
  ihave %Hlen := BigSepL2.bigSepL2_length $$ Hk
  isplitr
  · ipureintro; exact Hl
  iexists ph, ss, ps
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 Hh Hk
  ipureintro; exact Hlen

end laws

end EtcdPb
end EtcdGrove
end Perennial
