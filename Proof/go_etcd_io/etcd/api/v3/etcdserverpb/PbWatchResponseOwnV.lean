/-
**An owned `*WatchResponse` at a known struct value** (2026-12-21, for `v3rpc.sendFragments`, which sizes an owned
response it later hands to the watch reply model's producer law, `v3rpc.pbWatchResponseU_send_intro`, whose premise
names the struct's `unknownFields`): `watchRespOwnV l v c ps`, `watchRespOwnP` (`PbWatchResponse.lean`) with the
struct value `v` a parameter instead of hidden, so that `WatchResponse.PbModelSize.specOwnedV` can say the call
changes the struct's size cache only. `watchRespOwnP_iff_V` relates the two.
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

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An owned `*WatchResponse` at `l` holding the struct value `v` and the content `c`** (I-W: the watch replies
the send loop builds): `watchRespOwnP`'s parts, the struct value named: its frozen `Header`, its slice of frozen
elements `ps` at some fraction, its unknown fields at some fraction. -/
def watchRespOwnV (l : Loc) (v : etcdserverpb.WatchResponse) (c : WatchRespC) (ps : List Loc) : IProp GF :=
  iprop(l ↦ v ∗
    ⌜v.WatchId' = c.watchId ∧ v.Created' = c.created ∧ v.Canceled' = c.canceled ∧
      v.CompactRevision' = c.compactRevision ∧ v.CancelReason' = c.cancelReason ∧
      v.Fragment' = c.fragment ∧ ufWire watchRespSchema c.uf⌝ ∗
    optHdr v.Header' c.header ∗ (∃ ds, v.Events' ↦*{ds} ps) ∗ ([∗list] p;e ∈ ps;c.events, eventRoC p e) ∗
    (∃ du, v.unknownFields' ↦*{du} c.uf))

open Iris.ProofMode in
/-- `watchRespOwnP` is `watchRespOwnV` at some struct value with the named header, slice and cache. -/
theorem watchRespOwnP_iff_V (l : Loc) (c : WatchRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc) :
    watchRespOwnP (GF := GF) l c sc ph ss ps ⊣⊢
      ∃ v : etcdserverpb.WatchResponse, watchRespOwnV l v c ps ∗
        ⌜v.Header' = ph ∧ v.Events' = ss ∧ v.sizeCache' = sc⌝ := by
  unfold watchRespOwnP watchRespOwnV
  constructor
  · iintro ⟨%v, Hl, %Hv, Hh, HS, Hks, HUs⟩
    obtain ⟨hph, hwi, hcr, hca, hcrv, hcn, hfr, hss, hsc, Huf⟩ := Hv
    subst hph hss hsc
    iexists v
    iframe Hl Hh HS Hks HUs
    ipureintro
    exact ⟨⟨hwi, hcr, hca, hcrv, hcn, hfr, Huf⟩, rfl, rfl, rfl⟩
  · iintro ⟨%v, ⟨Hl, %Hv, Hh, HS, Hks, HUs⟩, %He⟩
    obtain ⟨hwi, hcr, hca, hcrv, hcn, hfr, Huf⟩ := Hv
    obtain ⟨hph, hss, hsc⟩ := He
    subst hph hss hsc
    iexists v
    iframe Hl Hh HS Hks HUs
    ipureintro
    exact ⟨rfl, hwi, hcr, hca, hcrv, hcn, hfr, rfl, rfl, Huf⟩

end defs

end EtcdPb

end EtcdGrove
end Perennial
