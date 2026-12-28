/- Delete preserves a recipe-specific history invariant when the application's delete step does. -/
module
public import Proof.go_etcd_io.etcd.client.v3.KMPut

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open mvcc
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem isEtcdDeleteKVTodo_of_keep [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames) (pfx : GoString)
    (hkeep : ∀ (o : OpFull) (σ : KVState), γ.W σ.changes →
      γ.W (kvOpStep (.deleteRange (deleteWireOf o)) σ).changes)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
        kmInv γ ∗ kmReachedAt γ (W64 1) ⊢
      isEtcdDeleteKVTodo (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hinv, #H1⟩
  unfold isEtcdDeleteKVTodo
  iintro !> %key %sl %gs %lo %Φ !> ⟨Hlt, #Hopts, #Hlo, %Hp⟩ HΦ
  obtain ⟨hpan, hu, -, ht, hsz⟩ := Hp
  imod (todo_ctx (GF := GF) hAs) with ⟨%cd, #Hctx, #Hce⟩
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  -- the longer of the floor and the first revision's changes
  iunfold kmReachedAt at H1
  icases H1 with ⟨%l1, #Hl1, %H1l⟩
  ihave %Hcmp := mono_list_lb_valid γ.ch l0 l1 $$ Hl0 Hl1
  have h1z : sint.Z (W64 1) = 1 := by decide
  ihave ⟨%L, #HL, %HLl⟩ : ∃ L : List (List Change), monoListLbOwn γ.ch L ∗
      ⌜sint.Z lo ≤ L.length ∧ 1 ≤ L.length⌝ $$ []
  · rcases Hcmp with h | h
    · iexists l1; iframe Hl1; ipureintro
      have := h.length_le; omega
    · iexists l0; iframe Hl0; ipureintro
      have := h.length_le; omega
  ihave Hau := km_write_au γ L (.deleteRange (deleteWireOf (opDeleteModel key gs))) (hkeep _) $$ [$Hinv $HL]
  iunfold kvOpAu1 at Hau
  iunfold kvAu1 at Hau
  ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
  iapply (v3.kv.wp_Delete api γ.kv none false todoCtxVal cd key sl gs
    (kmWriteQ γ L (.deleteRange (deleteWireOf (opDeleteModel key gs))))) $$ [Hlt Hau]
  · (try iframe Hlt)
    iframe #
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
    iapply (deleteResult_of_km γ pfx lo _ hu L HLl.1 HLl.2 σ hok h63 hpost) $$ HQ
  · unfold deleteResult
    ileft
    ipureintro; exact Herr.1

end Perennial.EtcdGrove.client
end
