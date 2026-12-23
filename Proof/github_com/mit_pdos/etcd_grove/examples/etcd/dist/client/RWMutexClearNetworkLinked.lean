/- Keep the reader's release permission while passing the observed floor to
the writer. On successful Lock the writer may check the reader prefix using
the real client and release its own key regardless of how the check returns. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWMutexClearLinked
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RWNetLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Proof.context.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode Net client etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Only persistent evidence goes to the writer. RUnlock can still use
the original reader result while the writer waits. -/
theorem rwNetResult_reader (γ : KMNames) (m : Loc) (pfx : GoString) (id lo : w64) :
    rwNetResult (GF := GF) (EM := etcdModelOfKV γ) m pfx id .read lo GoInterface.nil ⊢
      rwNetResult (EM := etcdModelOfKV γ) m pfx id .read lo GoInterface.nil ∗
      ∃ (rkey : GoString) (h A : w64),
        keyCreatedAt (EM := etcdModelOfKV γ) pfx rkey [] id h ∗
        rwHeldAt (EM := etcdModelOfKV γ) pfx .read rkey h A ∗
        etcdReached (EM := etcdModelOfKV γ) A := by
  unfold rwNetResult
  iintro (⟨%He, %ek, %st, %A, Hkey, #Hcr, #HA, #Hh, %Hlo⟩ | ⟨%Hne, -⟩)
  · isplitl [Hkey]
    · ileft
      isplitl []
      · ipureintro; rfl
      iexists ek, st, A
      iframe Hkey Hcr HA Hh
      ipureintro; exact Hlo
    iexists st.key, st.rev, A
    iframe Hcr Hh HA
  · exact absurd rfl Hne

variable [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]

/-- The writer uses the floor passed from RLock. On nil, the KV field supports
the check in recipeWrite and the writer retains its key for Unlock. -/
theorem wp_Lock_reader_check [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [π : NetProtoGS]
    (cl : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (hauth : Γ.auth = false)
    (γ : KMNames) (hγ : γ.kv = Γ.kv) (hW : γ.W = recipeLog)
    (pfx rkey : GoString) (m : Loc) (rid wid h A : w64)
    (hlen : (readerPrefix pfx).length ≤ recipesPfxMax) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗
      levelTok 0 ∗ isNewClient cl eps V ∗ clientNoProxy cl ∗
      membersAt (Gg := hG.goose_globalGS) eps Γ ∗ kmInv γ ∗
      keyCreatedAt (EM := etcdModelOfKV γ) pfx rkey [] rid h ∗
      rwHeldAt (EM := etcdModelOfKV γ) pfx .read rkey h A ∗
      etcdReached (EM := etcdModelOfKV γ) A ∗
      rwNetKey (EM := etcdModelOfKV γ) m pfx none ∗
      rwNetMethods (EM := etcdModelOfKV γ) m pfx wid }}
    (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.experimental.recipes.RWMutex.ty
      @!! go!"Lock")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ (⌜err = GoInterface.nil⌝ ∗
        ∃ (ek : Loc) (st : RemoteKVSt) (B : w64) (kv : GoInterfaceOk),
          rwNetKey (EM := etcdModelOfKV γ) m pfx (some (ek, st)) ∗
          etcdReached (EM := etcdModelOfKV γ) B ∗ ⌜st.kv ≠ GoInterface.nil⌝ ∗
          clientKVAddr cl ↦□ GoInterface.ok kv ∗
          □ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (sl : GoSlice),
            {{ levelTok 0 ∗ context.isContext ci cd ∗ metadata.outgoingCtxOkC ci ∗
                optsAt sl [withPrefixM] }}
              (App (App (App (Val #(methods kv.ty go!"Get" kv.v))
                (Val #(GoInterface.ok ci))) (Val #(readerPrefix pfx))) (Val #sl))
            {{ (resp : Loc) (e : GoInterface), RET (PairV #resp #e); levelTok 0 ∗ statusErrOk e ∗
                (⌜e ≠ GoInterface.nil⌝ ∨ (⌜e = GoInterface.nil⌝ ∗
                  readerReadAfter γ pfx h B resp)) }})) }} := by
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  iintro %Φ ⟨#Hpkg, Hlt, #Hcl, #Hnp, #Hm, #Hinv, #Hr, #Hra, #HA, Hkey, #Hmethods⟩ HΦ
  ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HallW := ctxErrClientAllW_of EtcdGrove.context.wp_ErrAny hAs $$ Pctx
  ihave #Hall : ctxErrClientAll (GF := GF) $$ []
  · rw [show ctxErrClientAll (GF := GF) = ctxErrClientAllW by rfl]
    iexact HallW
  ihave ⟨%api, #Hapi⟩ := kvClient_of_new cl eps V Γ $$ [$Hcl $Hnp $Hm]
  ihave #HK := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hapi
  ihave #Hkv : isKv (GF := GF) api γ.kv false $$ []
  · rw [hγ]; iexact HK
  iunfold kvClientAt at Hapi
  icases Hapi with ⟨-, -, #Hfield, -⟩
  iunfold rwNetMethods at Hmethods
  icases Hmethods with ⟨-, -, #Hlock, -⟩
  iapply Hlock $$ %none %A [$Hlt $Hkey $HA]
  inext
  iintro %err ⟨Hlt, Hres⟩
  iapply HΦ
  iframe Hlt
  iunfold rwNetResult at Hres
  icases Hres with (⟨%He, %ek, %st, %B, Hk, #Hcr, #HB, #Hwb, %Hp⟩ | ⟨%Hne, -⟩)
  · iright
    isplitl []
    · ipureintro; exact He
    iexists ek, st, B, kvIfaceOf api
    iframe Hk HB Hfield
    isplitl []
    · ipureintro; exact Hp.2
    iintro !> %ci %cd %sl %Ψ !> ⟨Hlt, #Hctx, #Hmd, #Ho⟩ HΨ
    ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hmd]
    iunfold ctxErrClientAll at Hall
    ihave #He := Hall $$ %ci %cd Hctx
    iapply (wp_Get_after_writer api γ hW pfx rkey st.key rid wid h st.rev A B Hp.1 ci cd sl)
      $$ [$Pc $Hlt $Hkv $Hinv $Hok $He $Ho $HB $Hr $Hra $Hcr $Hwb] [HΨ]
    · ipureintro; exact hlen
    iexact HΨ
  · ileft; ipureintro; exact Hne

end Perennial.EtcdGrove.recipes
end
