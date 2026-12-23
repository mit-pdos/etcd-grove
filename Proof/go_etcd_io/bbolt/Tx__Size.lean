/-
The proof of `Spec/go_etcd_io/bbolt/Tx__Size.lean` (U5, `notes/bbolt-proof-plan.md`): the meta
copy's `pgid` (a reader's `rtxFrac`, a writer's `txFields`) times the page size (`dbFixed`).
-/
module

public import Spec.go_etcd_io.bbolt.Tx__Size
public import Spec.go_etcd_io.bbolt.internal.common.Meta__Pgid
public import Proof.go_etcd_io.bbolt.Inv.Tx
import Proof.go_etcd_io.bbolt.Read.WriteTo
import all Spec.go_etcd_io.bbolt.Api
import all Spec.go_etcd_io.bbolt.Tx__Size

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

private instance isBoltP_persistent_sz [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace) (db : Loc)
    (p : BFile) (sp : Loc) (t0 : Nat) : Persistent (isBoltP (GF := GF) B N db p sp t0) := by
  unfold isBoltP; infer_instance

private instance isBoltCoreP_persistent_sz [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace) (db : Loc)
    (p : BFile) (sp : Loc) (t0 : Nat) : Persistent (isBoltCoreP (GF := GF) B N db p sp t0) := by
  unfold isBoltCoreP dblAt t0At dbFixed dbLogger; infer_instance

private instance reg_persistent_sz (tx : Loc) (B : BNs) (r : TxReg) :
    Persistent (reg (GF := GF) tx B r) := by
  unfold reg; infer_instance

private instance viewOf_persistent_sz (r : TxReg) (v : View) :
    Persistent (viewOf (GF := GF) r v) := by
  unfold viewOf; infer_instance

/-- What `Tx.Size` reads of a transaction: its meta copy, its database and the page size. -/
theorem boltTxDef_size_acc [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (B : BNs) (N : Namespace) (tx : Loc) (q : Qp)
    (T : TxView) :
    boltTxDef (GF := GF) B N tx q T ⊢ ∃ (m : Loc) (mv : internal.common.Meta) (db : Loc)
      (dq dq' : DFrac), tx.[Tx, go!"meta"] ↦{dq} m ∗ m ↦{dq} mv ∗ tx.[Tx, go!"db"] ↦{dq'} db ∗
      db.[DB, go!"pageSize"] ↦□ W64 4096 ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗
      ⌜T.rw = false → mv.pgid'.toNat * 4096 ≤ 0xFFFFFFFFFFFF⌝ ∗
      (tx.[Tx, go!"meta"] ↦{dq} m -∗ m ↦{dq} mv -∗ tx.[Tx, go!"db"] ↦{dq'} db -∗
        boltTxDef B N tx q T) := by
  unfold boltTxDef
  split
  · iintro ⟨%db, %p, %sp, %t0, %r, %c, %X, %Hc, #Hreg, #Hb, Hv, Hex, Hw⟩
    ihave #Hps : db.[DB, go!"pageSize"] ↦□ W64 4096 $$ []
    · unfold isBoltP isBoltCoreP dbFixed
      icases Hb with ⟨⟨-, -, -, -, -, ⟨$, -⟩, -⟩, -⟩
    ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
    · unfold isBoltP isBoltCoreP
      icases Hb with ⟨⟨-, -, -, $, -⟩, -⟩
    unfold wtxFrac wtxHeap txFields
    icases Hw with ⟨⟨%Hok, ⟨Hw1, Hw2, Hm, Hw4⟩, Hrest⟩, Hw'⟩
    icases Hw4 with ⟨Hw5, Hw6, Hw7, Hmv, Hw8⟩
    icases Hw' with ⟨Hf, Hvc, Hst, Hbk, Hnl, Hdb, Hrest'⟩
    iexists X.t.t.meta', X.t.mv, r.db, DFrac.own q, DFrac.own (txDbQ q)
    iframe Hm Hmv Hdb
    obtain ⟨hT, rfl, hrw⟩ := Hc
    iframe Hps Hpk
    isplitr
    · ipureintro; intro h; simp_all
    iintro Hm Hmv Hdb
    iexists r.db, p, sp, t0, r, c, X
    iframe Hreg Hb Hv Hex
    isplitr
    · ipureintro; exact ⟨hT, rfl, hrw⟩
    iframe
    ipureintro; exact Hok
  · iintro ⟨%db', Hr, #Hb'⟩
    unfold rdTx rtxFrac
    icases Hr with ⟨%db, %p, %sp, %t0, %r, %c, %v, %mv, %k, %Hc, #Hreg, #Hcore, Hv, Hex,
      ⟨%t, Hw, Hmg, Hme, Hrb, Hfp, Hpg, Hch, Hwf, Hdb, Hmv, Hvc, Hmap, #Hvo, Hrdx, %Hf⟩, Hpool⟩
    ihave #Hps : db.[DB, go!"pageSize"] ↦□ W64 4096 $$ []
    · unfold isBoltCoreP dbFixed
      icases Hcore with ⟨-, -, -, -, -, ⟨$, -⟩, -⟩
    ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt $$ []
    · unfold isBoltCoreP
      icases Hcore with ⟨-, -, -, $, -⟩
    iexists t.meta', mv, r.db, DFrac.own q, DFrac.own (txDbQ q)
    iframe Hme Hmv Hdb
    obtain ⟨hT, rfl, hrw, hsrc⟩ := Hc
    iframe Hps Hpk
    ihave %Hpg : ⌜mv.pgid'.toNat * 4096 ≤ 0xFFFFFFFFFFFF⌝ $$ [Hrdx]
    · unfold rdx rdxC
      icases Hrdx with ⟨⟨%fx, ⟨%C, -, %HC⟩, -⟩, -⟩
      obtain ⟨hok, -, -, hhwm, hmv, -⟩ := HC
      have := hok.2.2.2.2.2.2.1.2.2.1
      ipureintro; rw [hmv, this]; exact hhwm
    isplitr
    · ipureintro; exact fun _ => Hpg
    iintro Hme Hmv Hdb
    iexists db'
    iframe Hb'
    iexists r.db, p, sp, t0, r, c, v, mv, k
    iframe Hreg Hcore Hv Hex Hpool
    isplitr
    · ipureintro; exact ⟨hT, rfl, hrw, hsrc⟩
    iexists t
    iframe
    iframe Hvo
    ipureintro; exact Hf

theorem Tx.Size.wp_proof (wp_Pgid : internal.common.Meta.Pgid.spec (GF := GF) (hG := hG)) :
    Tx.Size.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q T
  wp_start as Ht
  unfold boltTx
  icases boltTxDef_size_acc _ _ tx q T $$ Ht with ⟨%m, %mv, %db, %dq, %dq', Hm, Hmv, Hdb, #Hps, #Hpk, %Hpg, Hcl⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Pgid $$ [$Hpkg $Hmv] as Hmv
  iapply HΦ
  isplitl [Hcl Hm Hmv Hdb]
  · iapply Hcl $$ Hm Hmv Hdb
  ipureintro
  intro hro
  have h := Hpg hro
  have hlt : mv.pgid'.toNat * 4096 < 2 ^ 63 := by omega
  simp only [sint.Z] at *
  constructor <;> word

theorem Tx.Size.wp_proofExact (wp_Pgid : internal.common.Meta.Pgid.spec (GF := GF) (hG := hG)) :
    Tx.Size.specExact (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q D
  wp_start as Ht
  unfold boltTx
  icases boltTxDef_size_acc _ _ tx q (TxView.ro D) $$ Ht with
    ⟨%m, %mv, %db, %dq, %dq', Hm, Hmv, Hdb, #Hps, #Hpk, %Hpg, Hcl⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt.internal.common $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Pgid $$ [$Hpkg $Hmv] as Hmv
  have h := Hpg rfl
  iapply HΦ
  isplitl [Hcl Hm Hmv Hdb]
  · unfold Tx.Size.specExact.measured
    iexists m, mv, dq
    iframe Hm Hmv
    isplitr
    · ipureintro; word
    iintro Hm Hmv
    iapply Hcl $$ Hm Hmv Hdb
  ipureintro
  simp only [sint.Z] at *
  constructor <;> word

/-- Measure a share without executing any Go code. A caller can reserve shares before
forking the two goroutines, so that the pipe contract can name the size in advance. -/
theorem Tx.Size.specExact.reserve [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (tx : Loc) (γ : BoltName) (q : Qp) (D : Data) :
    boltTx (GF := GF) tx γ q (TxView.ro D) ⊢
      ∃ size : Nat, ⌜0 < size ∧ size ≤ boltMaxMapSize⌝ ∗ Tx.Size.specExact.measured tx size (boltTx tx γ q (TxView.ro D)) := by
  unfold boltTx
  iintro Ht
  icases (boltTx_rdTx _ _ tx _ _ rfl).1 $$ Ht with ⟨%db, Hr, #Hdb⟩
  icases rdTx_wt_acc _ _ tx _ _ $$ Hr with
    ⟨%K, %v, %mv, %k, %m, %l, %fx, -, -, -, Hwf, Hm, Hmv, Hd, #HC, Hk, Hf, Hmap, Hcl⟩
  iexists (mv.pgid'.toNat * 4096)
  isplitr
  · iunfold rdxC at HC
    icases HC with ⟨%C, -, %HC⟩
    obtain ⟨hCok, hCtree, -, hChwm, hmvC, -⟩ := HC
    have hpg : mv.pgid'.toNat = C.hwm := by rw [hmvC]; exact hCok.2.2.2.2.2.2.1.2.2.1
    have h2 : 3 ≤ C.hwm := by
      obtain ⟨⟨hwf, -⟩, -⟩ := hCtree
      cases hwf with
      | page _ _ h2 h3 _ _ _ _ => omega
    ipureintro; rw [hpg]; exact ⟨by omega, hChwm⟩
  unfold Tx.Size.specExact.measured
  iexists m, mv, DFrac.own q
  iframe Hm Hmv
  isplitr
  · ipureintro; rfl
  iintro Hm Hmv
  iapply (boltTx_rdTx _ _ tx _ _ rfl).2
  iexists db
  iframe Hdb
  iapply Hcl $$ Hwf Hm Hmv Hd Hk Hf Hmap

end proof

end bbolt
end EtcdGrove
end Perennial
