/-
The full-share and timer paths use the same resume proof.
The hypotheses are the callees' specs, in the order of `etc/link-lean-first-mvcc.txt`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__compactLockfree
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__checkPrevCompactionCompleted
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__updateCompactRev
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.TODO
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__compact
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.CmpCbDefs

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

private theorem mvcc.wr_share_frozen_excl (γ : mvcc.StoreNames) (q : Qp) :
    mvcc.slotF (GF := GF) γ ∗ (ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q) ⊢ False := by
  iintro ⟨HF, -, HS⟩
  iunfold mvcc.slotF at HF
  iapply mvcc.api.shareTok_excl γ.api q $$ [HF HS]
  iframe HF HS

private theorem mvcc.wr_share_restoring_excl (γ : mvcc.StoreNames) (q : Qp) :
    ghostVar (GF := GF) γ.wr 1 () ∗ mvcc.slotFr γ ∗
      (ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q) ⊢ False := by
  iintro ⟨H1, -, H2, -⟩
  ihave %Hv := ghostVar_valid_2 γ.wr () 1 () 1 $$ H1 H2
  exact absurd Hv.1 (Qp_one_add_not_le _)

theorem mvcc.store.compactLockfree.wp_proofAtShare (q : Qp)
    (h0 : mvcc.store.checkPrevCompactionCompleted.spec (GF := GF) (hG := hG))
    (h1 : mvcc.store.updateCompactRev.spec (GF := GF) (hG := hG))
    (h2 : traceutil.TODO.spec (GF := GF) (hG := hG))
    (h3 : mvcc.store.compact.spec (GF := GF) (hG := hG)) :
    mvcc.store.compactLockfree.specAt (GF := GF) (hG := hG) q := by
  intro s γ rev cp P hk Pre Q Post dq X Y F hcmp hlt h1r
  wp_start as Hentry
  ihave #Htu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  (try wp_auto)
  iunfold mvcc.resumeEntry at Hentry
  icases Hentry with ⟨%b, %db, %r, %R, %hr, #Hread, Hfb, HR, Hready⟩
  wp_apply (h0.2 s b db r R hr) $$ [$Hfb $HR] as %pcc ⟨Hfb, HR, %Hpcc⟩
  · iframe #
  subst pcc
  imod Hready $$ Hfb HR with
    ⟨⟨#Hs, Hmu, Hright, #HpermR, Hctx, HRTok, #HsupM, Hwr, Hsh, HX, #Hreq⟩, Hfinish⟩
  (try wp_auto)
  ihave Hcb := mvcc.cmpCb_refl (GF := GF) γ (sint.Z rev) cp
  wp_apply (h1.1 s γ rev (sint.Z rev) cp P hk dq Pre Q Post
      iprop(ghostVar γ.wr 1 () ∗ mvcc.api.shareTok γ.api q) iprop(True) iprop(True) iprop(False)
      X Y hcmp (fun _ => Int.le_refl _) h1r
      (mvcc.wr_share_frozen_excl γ q) (mvcc.wr_share_restoring_excl γ q))
    $$ [$Hmu $Hright $Hctx $HRTok $Hwr $Hsh $Hcb $HX] as %ch %prev %err ⟨HRTok, Hhook, ⟨Hwr, Hsh⟩, Hres⟩
  · iframe #
  (try wp_auto)
  icases Hres with (⟨⟨%Herr, %Hch, %Hprev, %Hlt, %Hle'⟩, Hmu, Hright, HPost, #Hjob, Hlag, -, HY⟩ |
    ⟨⟨%Hle, %Hcp, %Hprev⟩, -⟩ | ⟨-, -, -, -, -, Hf, -⟩)
  · subst Herr
    (try wp_auto)
    wp_apply h2 as %t ⟨%Ht, Htrc⟩
    (try wp_auto)
    icases Hright with ⟨%o', Hfs, Hq, Hrclose⟩
    wp_apply (h3 s γ t rev prev false true mvcc.q8 o' (sint.Z rev) Ht
      (Int.le_refl _) (by simp)) $$ [$Hjob $Hq $Htrc $Hfs]
      as %ch' ⟨#Hch', Hq, -, Hfs⟩
    ihave Hright := Hrclose $$ Hfs Hq
    (try wp_auto)
    iapply HΦ
    isplitr; · ipureintro; rfl
    iapply Hfinish $$ %ch'
    iframe HRTok Hhook Hwr Hsh
    iframe Hmu HPost Hch' Hlag HY
    iframe Hright
    iunfold mvcc.compactJobPre at Hjob
    icases Hjob with ⟨-, -, -, #Hlb, -, -⟩
    iexact Hlb
  · exfalso; omega
  · iexfalso; iexact Hf

theorem mvcc.store.compactLockfree.wp_proof
    (h0 : mvcc.store.checkPrevCompactionCompleted.spec (GF := GF) (hG := hG))
    (h1 : mvcc.store.updateCompactRev.spec (GF := GF) (hG := hG))
    (h2 : traceutil.TODO.spec (GF := GF) (hG := hG))
    (h3 : mvcc.store.compact.spec (GF := GF) (hG := hG)) :
    mvcc.store.compactLockfree.spec (GF := GF) (hG := hG) := by
  exact mvcc.store.compactLockfree.wp_proofAtShare 1 h0 h1 h2 h3

end proof

end EtcdGrove
end Perennial
