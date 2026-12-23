/- The two bbolt operations in the backup test's history read, with an
appending visitor. The visitor can fail, e.g. on a nil value. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked
public import Proof.go_etcd_io.bbolt.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe.Restore

open Iris Iris.BI Iris.ProofMode Fs _root_.Perennial.go_etcd_io.etcd.server.v3.storage

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [go_etcd_io.bbolt.Assumptions]

/-- The visitor is responsible for one append on success. No order,
completeness, or expected sequence of visits is assumed. -/
def appends (tx : Loc) (γ : bbolt.BoltName) (q : Qp) (V : bbolt.TxView)
    (fn : GoFunc) (acc : List Ent → IProp GF) : IProp GF :=
  iprop(□ ∀ (prev : List Ent) (e : Ent) (k v : GoSlice),
    {{ acc prev ∗ bbolt.boltTx tx γ q V ∗ ⌜k ≠ slice.nil⌝ ∗
        bbolt.txBytes tx γ k e.1 ∗ bbolt.txBytes tx γ v e.2 }}
      (App (App (Val #fn) (Val #k)) (Val #v))
    {{ (err : GoInterface), RET #err; bbolt.boltTx tx γ q V ∗
        (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ acc (prev ++ [e]))) }})

/-- Read exactly the ordered contents of the Key bucket on success. -/
theorem wp_forEach (tx : Loc) (γ : bbolt.BoltName) (q : Qp) (V : bbolt.TxView)
    (b : Loc) (fn : GoFunc) (acc : List Ent → IProp GF)
    (rows : List Ent) (hs : history V.cur = some rows) :
    {{ bbolt.boltTx tx γ q V ∗ bbolt.boltBkt tx γ b schema.keyName (V.gen schema.keyName) ∗
        acc [] ∗ appends tx γ q V fn acc }}
      (App (Val (b @!! go.GoType.PointerType go_etcd_io.bbolt.Bucket.ty @!! go!"ForEach")) (Val #fn))
    {{ (err : GoInterface), RET #err; bbolt.boltTx tx γ q V ∗
        (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ acc rows)) }} := by
  unfold history at hs
  obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.mp hs
  rw [bktEnts_eq] at he
  subst rows
  let es := bbolt.bktEnts m
  unfold appends
  iintro %Φ ⟨Ht, #Hb, Ha, #Hf⟩ HΦ
  wp_apply (bbolt.Bucket.wp_ForEach tx γ q V b schema.keyName m fn
    (fun i => acc (es.take i)) (fun _ _ => iprop(True)))
    $$ [Ht Ha] as %err ⟨Ht, Hr⟩
  · iframe Ht Hb %hm
    rw [List.take_zero]
    iframe Ha
    iintro !> %i %k %v !> %Ψ ⟨%Hi, Ha, #Hc, Ht⟩ HΨ
    obtain ⟨e, he⟩ : ∃ e, (bbolt.bktEnts m)[i]? = some e := ⟨_, List.getElem?_eq_getElem Hi⟩
    unfold bbolt.curAt
    rw [he]
    icases Hc with ⟨%hk, #Hk, #Hv⟩
    wp_apply Hf $$ %(es.take i) %e %k %v [Ha Ht] as %err ⟨Ht, Hr⟩
    · iframe Ha Ht Hk Hv %hk
    iapply HΨ
    iframe Ht
    icases Hr with (%hne | ⟨%hn, Ha⟩)
    · iright; iframe %hne
    · ileft; iframe %hn
      rw [List.take_add_one, show es[i]? = some e from he, Option.toList_some]
      iexact Ha
  iapply HΦ
  iframe Ht
  icases Hr with (⟨%hn, Ha⟩ | ⟨%i, %hne, -⟩)
  · iright; iframe %hn
    unfold es
    rw [List.take_length]
    iexact Ha
  · ileft; ipureintro; exact hne.1

/-- Look up Key in a read transaction and expose the ForEach contract on
the returned handle. Use the original database for the first read, then its image after
the membership and consistent-index updates. Both return the same rows on success. -/
theorem wp_bucket (tx : Loc) (γ : bbolt.BoltName) (q : Qp) (V : bbolt.TxView)
    (name : GoSlice) (dq : DFrac) (D : Data)
    (hr : V.rw = false)
    (hdb : V.cur = D ∨ ∃ old removed peers, V.cur = rewritten D old removed peers) :
    {{ bbolt.boltTx tx γ q V ∗ name ↦*{dq} schema.keyName }}
      (App (Val (tx @!! go.GoType.PointerType go_etcd_io.bbolt.Tx.ty @!! go!"Bucket")) (Val #name))
    {{ (b : Loc), RET #b; bbolt.boltTx tx γ q V ∗ name ↦*{dq} schema.keyName ∗
        (⌜b = Loc.null ∧ history D = none⌝ ∨
         (∃ rows : List Ent, ⌜b ≠ Loc.null ∧ history D = some rows⌝ ∗
           □ ∀ (fn : GoFunc) (acc : List Ent → IProp GF),
             {{ bbolt.boltTx tx γ q V ∗ acc [] ∗ appends tx γ q V fn acc }}
               (App (Val (b @!! go.GoType.PointerType go_etcd_io.bbolt.Bucket.ty @!! go!"ForEach")) (Val #fn))
             {{ (err : GoInterface), RET #err; bbolt.boltTx tx γ q V ∗
                 (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ acc rows)) }})) }} := by
  have hs : history V.cur = history D := by
    rcases hdb with h | ⟨old, removed, peers, h⟩
    · rw [h]
    · rw [h, history_eq]
  iintro %Φ ⟨Ht, Hname⟩ HΦ
  wp_apply bbolt.Tx.wp_Bucket tx γ q V name schema.keyName dq false
    $$ [Ht Hname] as %b ⟨Ht, Hname, Hr⟩
  · simp only [Bool.false_eq_true, ite_false]
    iframe Ht Hname
    ipureintro; simp [hr]
  iapply HΦ
  iframe Ht Hname
  icases Hr with (%hn | ⟨%hn, #Hb⟩)
  · ileft; ipureintro
    exact ⟨hn.2, by rw [← hs, history, hn.1]; rfl⟩
  · iright
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hn.1
    have he : history V.cur = some (bktEnts m) := by rw [history, hm]; rfl
    iexists bktEnts m
    isplitr
    · ipureintro; exact ⟨hn.2, hs.symm.trans he⟩
    iintro !> %fn %acc !> %Ψ ⟨Ht, Ha, Hfn⟩ HΨ
    iapply wp_forEach tx γ q V b fn acc (bktEnts m) he $$ %Ψ [Ht Ha Hfn] HΨ
    iframe Ht Hb Ha Hfn

end Perennial.EtcdGrove.backend.SnapshotPipe.Restore
