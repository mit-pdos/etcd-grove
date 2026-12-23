/-
A snapshot has a single owner of its retry stream. Keep the mutable fields
with that owner and use a reader slot for the wrapper's mutex operations.
Both send operations record their effect before calling the physical stream.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth
public import Perennial.Proof.sync.Results

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.go_etcd_io.etcd.client.v3 (serverStreamingRetryingStream)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

def retryCall (ci : GoInterfaceOk) (fn : GoString) (m : val) (P : IProp GF) (Q : GoInterface → IProp GF) : IProp GF :=
  iprop({{ P }} (App (Val #(methods ci.ty fn ci.v)) (Val m)) {{ (err : GoInterface), RET #err; Q err }})

variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem serverStreamingRetryingStream.getStream.wp_proof (s : Loc) (st : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ st }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"getStream")) (Val #()))
    {{ RET #st; retryMu s ∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ st }} := by
  wp_start as ⟨Hmu, Hst⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply (sync.RWMutex.wp_RLock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
  try wp_auto
  wp_apply (sync.RWMutex.wp_RUnlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
  try wp_auto
  iapply HΦ
  iframe Hmu Hst

theorem serverStreamingRetryingStream.setStream.wp_proof (s : Loc) (old new : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ old }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"setStream")) (Val #new))
    {{ RET #(); retryMu s ∗ s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ new }} := by
  wp_start as ⟨Hmu, Hst⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_apply (sync.RWMutex.wp_Lock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
  try wp_auto
  wp_apply (sync.RWMutex.wp_Unlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
  try wp_auto
  iapply HΦ
  iframe Hmu Hst

/-- The buffer grows even when the physical send returns an error. -/
theorem serverStreamingRetryingStream.SendMsg.wp_proof (s : Loc) (ci : GoInterfaceOk)
    (m : GoInterface) (xs : List GoInterface) (P : IProp GF) (Q : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ GoInterface.ok ci ∗ retryBuffer s xs ∗
       P ∗ retryCall ci go!"SendMsg" #m P Q }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"SendMsg")) (Val #m))
    {{ (err : GoInterface), RET #err; retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ GoInterface.ok ci ∗
       retryBuffer s (xs ++ [m]) ∗ Q err }} := by
  wp_start as ⟨Hmu, Hst, Hbuf, HP, Hsend⟩
  iunfold retryBuffer at Hbuf
  icases Hbuf with ⟨%sl, Hf, Hsl, Hcap⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_apply (sync.RWMutex.wp_Lock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [m]
  isplitr
  · ipureintro; rfl
  iintro %one ⟨Hone, -⟩
  try wp_auto
  wp_apply wp_slice_append sl xs _ [m] (DFrac.own 1) $$ [$Hsl $Hcap $Hone] as %sl' ⟨Hsl, Hcap, -⟩
  try wp_auto
  wp_apply (sync.RWMutex.wp_Unlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
  try wp_auto
  wp_apply serverStreamingRetryingStream.getStream.wp_proof s (GoInterface.ok ci)
    $$ [$Hpkg $Hmu $Hst] as ⟨Hmu, Hst⟩
  try wp_auto
  iunfold retryCall at Hsend
  wp_apply Hsend $$ HP as %err HQ
  try wp_auto
  iapply HΦ
  iframe Hmu Hst HQ
  iunfold retryBuffer
  iexists sl'
  iframe Hf Hsl Hcap

/-- The wrapper marks the send side closed even if the physical call fails. -/
theorem serverStreamingRetryingStream.CloseSend.wp_proof (s : Loc) (ci : GoInterfaceOk)
    (closed : Bool) (P : IProp GF) (Q : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ GoInterface.ok ci ∗
       s.[serverStreamingRetryingStream, go!"wasClosedSend"] ↦ closed ∗
       P ∗ retryCall ci go!"CloseSend" #() P Q }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"CloseSend")) (Val #()))
    {{ (err : GoInterface), RET #err; retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ GoInterface.ok ci ∗
       s.[serverStreamingRetryingStream, go!"wasClosedSend"] ↦ true ∗ Q err }} := by
  wp_start as ⟨Hmu, Hst, Hclosed, HP, Hclose⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_apply (sync.RWMutex.wp_Lock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
  try wp_auto
  wp_apply (sync.RWMutex.wp_Unlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
  try wp_auto
  wp_apply serverStreamingRetryingStream.getStream.wp_proof s (GoInterface.ok ci)
    $$ [$Hpkg $Hmu $Hst] as ⟨Hmu, Hst⟩
  try wp_auto
  iunfold retryCall at Hclose
  wp_apply Hclose $$ HP as %err HQ
  try wp_auto
  iapply HΦ
  iframe Hmu Hst Hclosed HQ

/-- The callback supplies the physical send and close permissions. Its caller
can retain all receive-side resources in the continuation `K`. -/
def retryFresh (Req Rep : StreamMsg GF) (m : Req.M) (R : IProp GF)
    (K : GoInterface → IProp GF) (cs : GoInterface) : IProp GF :=
  iprop(∃ (γ : StreamNames) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd : context.ContextDesc (IProp GF))
    (Ok : IProp GF → Prop) (E : GoInterface → IProp GF) (Cx : GoInterfaceOk → Prop),
    ⌜Ok R⌝ ∗ cliStreamIs cs γ Req Rep (fun _ _ => iprop(True)) Md Dn cd Ok E Cx ∗
    cliSendTok (Req := Req) γ [] ∗ (upClosed (Req := Req) γ [m] -∗ K cs))

set_option maxHeartbeats 3000000 in
theorem serverStreamingRetryingStream.reestablishStreamAndResendBuffer.wp_proof
    (s : Loc) (f : GoFunc) (ctx : GoInterfaceOk) (Req Rep : StreamMsg GF)
    (l : Loc) (m : Req.M) (hlen : Req.wireLen m < grpcMsgMax)
    (P R : IProp GF) (K : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"streamerCall"] ↦□ f ∗
       retryBuffer s [msgAny Req.ty l] ∗ Req.send l m ∗ P ∗
       ({{ P }} (App (Val #f) (Val #(GoInterface.ok ctx)))
        {{ (cs err : GoInterface), RET (PairV #cs #err); R ∗
          ((⌜err = GoInterface.nil⌝ ∗ retryFresh Req Rep m R K cs) ∨ cliOpenErr err) }}) }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"reestablishStreamAndResendBuffer")) (Val #(GoInterface.ok ctx)))
    {{ (cs err : GoInterface), RET (PairV #cs #err); retryMu s ∗
       retryBuffer s [msgAny Req.ty l] ∗ Req.send l m ∗ R ∗
       ((⌜err = GoInterface.nil⌝ ∗ K cs) ∨ (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }} := by
  wp_start as ⟨Hmu, #Hf, Hbuf, Hreq, HP, Hopen⟩
  iunfold retryBuffer at Hbuf
  icases Hbuf with ⟨%sl, Hb, Hsl, Hcap⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  try wp_auto
  wp_apply (sync.RWMutex.wp_RLock _ (fun _ => iprop(True))) $$ [$Hsync $Hmu] as ⟨Hl, -⟩
  try wp_auto
  wp_apply (sync.RWMutex.wp_RUnlock _ (fun _ => iprop(True))) $$ [$Hsync $Hl] as Hmu
  try wp_auto
  wp_apply Hopen $$ HP as %cs %err ⟨HR, Hres⟩
  icases Hres with (⟨%he, Hfresh⟩ | #Herr)
  rotate_left
  ·
    iunfold cliOpenErr at Herr
    icases Herr with ⟨%he, #Hs, #Hc⟩
    cases err
    case nil => exact False.elim (he.1 rfl)
    try wp_auto
    iapply HΦ
    iframe Hmu Hreq HR
    isplitl [Hb Hsl Hcap]
    · iunfold retryBuffer
      iexists sl
      iframe Hb Hsl Hcap
    iright
    iunfold cliOpenErr
    iframe Hs Hc
    ipureintro; exact ⟨rfl, he⟩
  subst err
  iunfold retryFresh at Hfresh
  icases Hfresh with ⟨%γ, %Md, %Dn, %cd, %Ok, %E, %Cx, %hok, #Hst, Htok, HK⟩
  iunfold cliStreamIs at Hst
  icases Hst with ⟨%ci, %hcs, #Hsend, -, #Hclose, -⟩
  subst cs
  ihave %hs := ownSlice_len _ _ _ $$ Hsl
  try wp_auto
  wp_for_bind
  wp_for_step
  have hc : sint.Z (W64 0) < sint.Z sl.len := by
    simp only [List.length_cons, List.length_nil] at hs
    word
  simp only [decide_eq_true hc, ↓reduceIte]
  try wp_auto
  have h0 : 0 ≤ sint.Z (W64 0) := by word
  simp only [h0, hc, and_self, ↓reduceIte]
  wp_apply (wp_load_slice_index (t := go.any) sl (sint.Z (W64 0)) [msgAny Req.ty l]
    (DFrac.own 1) (msgAny Req.ty l) h0) $$ [Hsl] as Hsl
  · iframe; ipureintro; rfl
  try wp_auto
  wp_apply Hsend $$ %([] : List Req.M) %l %m %R [HR Htok Hreq] as %e ⟨HR, Hreq, Hres⟩
  · iframe HR Htok Hreq
    ipureintro
    exact ⟨hok, True.intro, hlen⟩
  icases Hres with (⟨%he, Htok⟩ | ⟨#Herr, -⟩)
  rotate_left
  · ihave #Herr' := cliOpenErr_of_cliStreamErr _ _ $$ Herr
    iunfold cliStreamErr at Herr
    icases Herr with ⟨%he, -⟩
    cases e
    case nil => exact False.elim (he.1 rfl)
    try wp_auto
    wp_for_post
    try wp_auto
    iapply HΦ
    iframe Hmu Hreq HR
    isplitl [Hb Hsl Hcap]
    · iunfold retryBuffer
      iexists sl
      iframe Hb Hsl Hcap
    iright
    iframe Herr'
    ipureintro; rfl
  subst e
  try wp_auto
  wp_for_post
  inext
  wp_for_step
  have hc' : ¬ sint.Z (W64 0 + W64 1) < sint.Z sl.len := by
    simp only [List.length_cons, List.length_nil] at hs
    word
  simp only [decide_eq_false hc', Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  rw [List.nil_append]
  wp_apply Hclose $$ %([m] : List Req.M) %R [HR Htok] as %e ⟨HR, Hup, Hres⟩
  · iframe HR Htok
    ipureintro
    exact hok
  icases Hres with (%he | #Herr)
  · subst e
    try wp_auto
    iapply HΦ
    iframe Hmu Hreq HR
    isplitl [Hb Hsl Hcap]
    · iunfold retryBuffer
      iexists sl
      iframe Hb Hsl Hcap
    ileft
    isplitr
    · ipureintro; rfl
    iapply HK $$ Hup
  ihave #Herr' := cliOpenErr_of_cliStreamErr _ _ $$ Herr
  iunfold cliStreamErr at Herr
  icases Herr with ⟨%he, -⟩
  cases e
  case nil => exact False.elim (he.1 rfl)
  try wp_auto
  iapply HΦ
  iframe Hmu Hreq HR
  isplitl [Hb Hsl Hcap]
  · iunfold retryBuffer
    iexists sl
    iframe Hb Hsl Hcap
  iright
  iframe Herr'
  ipureintro; rfl

/-- After the first send succeeds, only CloseSend remains. -/
def retrySent (Req Rep : StreamMsg GF) (m : Req.M) (R : IProp GF)
    (K : GoInterface → IProp GF) (cs : GoInterface) : IProp GF :=
  iprop(∃ (γ : StreamNames) (Md : GoString → GrpcMd → IProp GF)
    (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd : context.ContextDesc (IProp GF))
    (Ok : IProp GF → Prop) (E : GoInterface → IProp GF) (Cx : GoInterfaceOk → Prop),
    ⌜Ok R⌝ ∗ cliStreamIs cs γ Req Rep (fun _ _ => iprop(True)) Md Dn cd Ok E Cx ∗
    cliSendTok (Req := Req) γ [m] ∗ (upClosed (Req := Req) γ [m] -∗ K cs))

theorem serverStreamingRetryingStream.SendMsg.wp_proofFresh
    (s : Loc) (cs : GoInterface) (Req Rep : StreamMsg GF)
    (l : Loc) (m : Req.M) (hlen : Req.wireLen m < grpcMsgMax)
    (R : IProp GF) (K : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗ retryBuffer s [] ∗
       Req.send l m ∗ R ∗ retryFresh Req Rep m R K cs }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"SendMsg")) (Val #(msgAny Req.ty l)))
    {{ (err : GoInterface), RET #err; retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
       retryBuffer s [msgAny Req.ty l] ∗ Req.send l m ∗ R ∗
       ((⌜err = GoInterface.nil⌝ ∗ retrySent Req Rep m R K cs) ∨ cliOpenErr err) }} := by
  iintro %Φ ⟨#Hpkg, Hmu, Hcs, Hbuf, Hreq, HR, Hfresh⟩ HΦ
  iunfold retryFresh at Hfresh
  icases Hfresh with ⟨%γ, %Md, %Dn, %cd, %Ok, %E, %Cx, %hok, #Hst, Htok, HK⟩
  ihave #Hraw := Hst
  iunfold cliStreamIs at Hst
  icases Hst with ⟨%ci, %hcs, #Hsend, -⟩
  subst cs
  iapply (serverStreamingRetryingStream.SendMsg.wp_proof s ci (msgAny Req.ty l) []
    iprop(R ∗ Req.send l m ∗ cliSendTok (Req := Req) γ [])
    (fun e => iprop(R ∗ Req.send l m ∗
      ((⌜e = GoInterface.nil⌝ ∗ cliSendTok (Req := Req) γ [m]) ∨ cliOpenErr e)))) $$
    [Hmu Hcs Hbuf HR Hreq Htok]
  · iframe Hpkg Hmu Hcs Hbuf HR Hreq Htok
    iunfold retryCall
    iintro %Ψ !> ⟨HR, Hreq, Htok⟩ HΨ
    iapply Hsend $$ %([] : List Req.M) %l %m %R [HR Htok Hreq]
    · iframe HR Htok Hreq
      ipureintro; exact ⟨hok, True.intro, hlen⟩
    iintro !> %e ⟨HR, Hreq, Hres⟩
    iapply HΨ
    isimp only
    iframe HR Hreq
    icases Hres with (⟨%he, Htok⟩ | ⟨#Herr, -⟩)
    · isimp only [List.nil_append] at Htok; ileft; iframe %he; iexact Htok
    · iright; iapply cliOpenErr_of_cliStreamErr $$ Herr
  iintro !> %e ⟨Hmu, Hcs, Hbuf, HR, Hreq, Hres⟩
  iapply HΦ
  isimp only [List.nil_append] at Hbuf
  iframe Hmu Hcs Hbuf Hreq HR
  icases Hres with (⟨%he, Htok⟩ | #Herr)
  · ileft; iframe %he
    iunfold retrySent
    iexists γ, Md, Dn, cd, Ok, E, Cx
    iframe %hok Hraw Htok HK
  · iright; iexact Herr

theorem serverStreamingRetryingStream.CloseSend.wp_proofSent
    (s : Loc) (cs : GoInterface) (Req Rep : StreamMsg GF) (m : Req.M)
    (R : IProp GF) (K : GoInterface → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
       s.[serverStreamingRetryingStream, go!"wasClosedSend"] ↦ false ∗
       R ∗ retrySent Req Rep m R K cs }}
      (App (Val (s @!! go.GoType.PointerType serverStreamingRetryingStream.ty
        @!! go!"CloseSend")) (Val #()))
    {{ (err : GoInterface), RET #err; retryMu s ∗
       s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
       s.[serverStreamingRetryingStream, go!"wasClosedSend"] ↦ true ∗ R ∗
       ((⌜err = GoInterface.nil⌝ ∗ K cs) ∨ cliOpenErr err) }} := by
  iintro %Φ ⟨#Hpkg, Hmu, Hcs, Hclosed, HR, Hsent⟩ HΦ
  iunfold retrySent at Hsent
  icases Hsent with ⟨%γ, %Md, %Dn, %cd, %Ok, %E, %Cx, %hok, #Hst, Htok, HK⟩
  iunfold cliStreamIs at Hst
  icases Hst with ⟨%ci, %hcs, -, -, #Hclose, -⟩
  subst cs
  iapply (serverStreamingRetryingStream.CloseSend.wp_proof s ci false
    iprop(R ∗ cliSendTok (Req := Req) γ [m])
    (fun e => iprop(R ∗ upClosed (Req := Req) γ [m] ∗
      (⌜e = GoInterface.nil⌝ ∨ cliStreamErr e E)))) $$ [Hmu Hcs Hclosed HR Htok]
  · iframe Hpkg Hmu Hcs Hclosed HR Htok
    iunfold retryCall
    iintro %Ψ !> ⟨HR, Htok⟩ HΨ
    iapply Hclose $$ %([m] : List Req.M) %R [HR Htok]
    · iframe %hok HR Htok
    iexact HΨ
  iintro !> %e ⟨Hmu, Hcs, Hclosed, HR, Hup, Hres⟩
  iapply HΦ
  iframe Hmu Hcs Hclosed HR
  icases Hres with (%he | #Herr)
  · ileft; iframe %he; iapply HK $$ Hup
  · iright; iapply cliOpenErr_of_cliStreamErr $$ Herr

end Perennial.EtcdGrove
