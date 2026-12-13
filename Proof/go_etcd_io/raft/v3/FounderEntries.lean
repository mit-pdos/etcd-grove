/- Lean-first. G10/F4 (#92). Use the existing slice spec to retain nonemptiness. -/
module

public import Proof.go_etcd_io.raft.v3.Founder
public import Spec.go_etcd_io.raft.v3.raftLog__lastIndex
public import Spec.go_etcd_io.raft.v3.raftLog__slice

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-R. The first read after reset returns exactly the appended entry.
The floor premise comes from ownRaftLog_fl before append. The read is at
old last + 1, even if the old log was compacted to its base. -/
theorem raftLog.entries.wp_proof_reset
    (wp_last : raftLog.lastIndex.spec (GF := GF) (hG := hG))
    (wp_slice : raftLog.slice.spec (GF := GF) (hG := hG))
    (l : Loc) (ls : LogState) (id v : w64) (p : Progress) (e : EntryM) (maxSize : w64)
    (k : Int) (hr : ResetPr id (logLast ls) v p)
    (hf : uint.Z ls.fl ≤ uint.Z (logLast ls)) (hw : LogNoWrap ls) :
    let post := logAppend ls [e]
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ "Hlog" ∷ ownRaftLog l post ∗
        "#Hk" ∷ storPast post.storage k }}
      (App (App (Val (l @!! go.GoType.PointerType raftLog.ty @!! go!"entries")) (Val #p.next))
        (Val #maxSize))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        ownRaftLog l post ∗ ⌜err = interface.nil⌝ ∗ entsCutRO post.sn.sz maxSize sl [e] ∗
        ⌜post.snap = none → k < uint.Z p.next⌝ }} := by
  intro post
  have hl := hw.logLast
  have hn : uint.Z p.next = uint.Z (logLast ls) + 1 := by rw [hr.1]; word
  have he : uint.Z post.prev.index' + (post.sents.length : Int) + (post.uents.length : Int) =
      uint.Z p.next := by
    simp only [post, logAppend, List.length_append, List.length_cons, List.length_nil]
    rw [hn, hw.logLast_Z]; omega
  have hb : uint.Z post.prev.index' + 1 ≤ uint.Z p.next := by
    change uint.Z ls.prev.index' + 1 ≤ _
    rw [hn, hw.logLast_Z]; omega
  have hfl : uint.Z post.fl < uint.Z p.next := by change uint.Z ls.fl < _; omega
  wp_start as Hlog
  iNamed Hlog
  wp_auto
  icases ownRaftLog_nowrap l post $$ Hlog with ⟨%Hnw, Hlog⟩
  wp_apply wp_last l post $$ [$Hlog] as %li ⟨Hlog, %Hli⟩
  wp_if_destruct
  · exfalso; word
  wp_apply wp_last l post $$ [$Hlog] as %li2 ⟨Hlog, %Hli2⟩
  wp_apply wp_slice l post _ _ _ k (by word) $$ [$Hlog $Hk] as %sl %es %err ⟨Hlog, Hr⟩
  icases Hr with (⟨%Herr, Hsl, %Hes, -⟩ | ⟨%Hle, -, -⟩)
  · obtain ⟨Hne, -, -, Hpre, Hklo⟩ := Hes
    have hs : plogFrom post.prev (post.sents ++ post.uents) p.next = [e] :=
      Founder.reset_suffix hw hr e
    rw [hs] at Hpre
    have hEq : es = [e] := by
      obtain ⟨ys, hys⟩ := Hpre
      cases es with
      | nil => exact absurd rfl Hne
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hys
        rw [hys.1, hys.2.1]
    subst es
    iapply HΦ $$ %sl %err
    iframe Hlog Hsl
    ipureintro; exact ⟨Herr, Hklo⟩
  · exact absurd Hle.2.1 (Int.not_le.mpr hfl)

end Perennial.EtcdGrove
