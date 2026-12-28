/- The mutex's delete operation over etcd's KV service. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderClient
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceHistory
public import Proof.go_etcd_io.etcd.client.v3.KMPut

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode concurrency client

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- A range delete cannot introduce puts, so its update preserves the
fencing invariant even when the service permits multi-key deletes. -/
theorem isContenderDeleteKV_of_km_preserving [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames)
    (hkeep : ContenderWrites γ) (pfx : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ ctxErrClientAll ⊢
      isContenderDeleteKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hinv, #H1, #Hall⟩
  unfold isContenderDeleteKV
  iintro !> %ci %cd %key %sl %gs %lo %Φ !> ⟨Hlt, #Hctx, #Hmd, #Hopts, #Hlo, %Hp⟩ HΦ
  obtain ⟨hpan, hu, ht, hsz⟩ := Hp
  iunfold ctxErrClientAll at Hall
  ihave #Hce := Hall $$ %ci %cd Hctx
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
  -- Even a no-op delete must return a positive revision at least as high as lo.
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  iunfold kmReachedAt at H1
  icases H1 with ⟨%l1, #Hl1, %H1l⟩
  ihave %Hcmp := mono_list_lb_valid γ.ch l0 l1 $$ Hl0 Hl1
  obtain ⟨L, p0, p1, hL⟩ := km_longer_log Hcmp
  ihave #HL : monoListLbOwn γ.ch L $$ []
  · rcases hL with rfl | rfl
    · iexact Hl0
    · iexact Hl1
  have hlo : sint.Z lo ≤ L.length := by have := p0.length_le; omega
  have h1 : 1 ≤ L.length := by
    have := p1.length_le
    have hz : sint.Z (W64 1) = 1 := by decide
    omega
  ihave Hau := km_write_au γ L (.deleteRange (deleteWireOf (opDeleteModel key gs)))
    (hkeep.delete _) $$ [$Hinv $HL]
  iunfold kvOpAu1 at Hau
  iunfold kvAu1 at Hau
  ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
  iapply (v3.kv.wp_Delete api γ.kv none false ci cd key sl gs
    (kmWriteQ γ L (.deleteRange (deleteWireOf (opDeleteModel key gs))))) $$ [Hlt Hau]
  · iframe Hlt Pc HkvW Hok Hce Hopts
    isplitl []
    · ipureintro; exact ⟨hpan, ht, KVOp.inWO_none _⟩
    isplitl [Hau]
    · iexact Hau
    ipureintro; exact hsz
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  icases Hout with (⟨%Herr, %m, %σ, -, HQ, %Hs⟩ | ⟨%Herr, -⟩)
  · subst Herr
    obtain ⟨-, -, -, h63, hok, hpost⟩ := Hs
    iapply (deleteResult_of_km γ pfx lo _ hu L hlo h1 σ hok h63 hpost) $$ HQ
  · unfold deleteResult
    ileft
    ipureintro; exact Herr.1

theorem isContenderDeleteKV_of_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames)
    (P : GoString → Prop) (hW : γ.W = onePutLog P) (pfx : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
      kmInv γ ∗ kmReachedAt γ (W64 1) ∗ ctxErrClientAll ⊢
      isContenderDeleteKV (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx :=
  isContenderDeleteKV_of_km_preserving api γ (ContenderWrites.of_fence γ P hW) pfx

end Perennial.EtcdGrove.etcd_dist_client
