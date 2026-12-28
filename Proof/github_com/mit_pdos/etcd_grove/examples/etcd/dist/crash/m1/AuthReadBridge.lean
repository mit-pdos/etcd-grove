/- The Range and Txn service entries expose the client's stable auth names.
The handler executes against this server's local names. Transfer each
permission verdict and its floor to the stable history, and publish the
read's bound before sending its reply. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnRange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthFloorLink

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open authd

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

def memberView (Γ : DistView) (γa : auth.AuthNames) : DistView :=
  { Γ with au := fun _ => γa }

def readBridge (γa γ : auth.AuthNames) (k : KVNames) : IProp GF :=
  iprop(stableHist γ k ∗
    (□ ∀ (i : Nat) (st : auth.AuthState), auth.authStateAt γa i st ={⊤}=∗ auth.authStateAt γ i st) ∗
    (□ ∀ i : Nat, notCrashed ∗ auth.authPubLb γa i ={⊤}=∗ notCrashed ∗ auth.authPubLb γ i))

instance readBridge_persistent (γa γ : auth.AuthNames) (k : KVNames) :
    Persistent (readBridge (GF := GF) γa γ k) := by unfold readBridge; infer_instance

theorem readBridge_of_live (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (γa γ : auth.AuthNames)
    (k : KVNames) (hM : E.authMode = .on γa) (hk : kvCongr r.kv k)
    (hr : r.raft.raft.log = k.rlog) (hau : r.kv.au = true) :
    stableHist γ k ∗ floorLive γ k γa ∗ isServerReadM r.kv.au s E r ⊢ |={⊤}=> readBridge γa γ k := by
  rw [hau]
  iintro ⟨#Hs, #Hlive, #Hrd⟩
  ihave ⟨#Hrl, #Hkv, #Htie⟩ := isServerReadM_tie s E r $$ Hrd
  imod kvInvOn_c0 r.raft r.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imodintro
  iunfold readBridge
  iframe Hs
  isplitr
  · iintro !> %i %st #Hi
    iapply stableHist_transfer γ k E r γa hM hc hk hr i st
    iframe Hs Hrl Htie Hi
  · iintro !> %i ⟨Hnc, #Hi⟩
    iapply memberFloor_publish γ k E r γa hM hc hk hr i
    iframe Hlive Hnc Hrl Htie Hi

theorem readBridge_floor (Γ : DistView) (mid : w64) (γa : auth.AuthNames) (L₀ : List EntryModel)
    (m : Nat) :
    readBridge (GF := GF) γa (Γ.au mid) Γ.kv ∗ authFloorV (memberView Γ γa) mid L₀ m ⊢
      |={⊤}=> authFloorV Γ mid L₀ m := by
  unfold memberView authFloorV readBridge
  iintro ⟨⟨#Hs, #Hst, -⟩, %L, %i, %h, #HL, #Hi, -⟩
  imod Hst $$ %i %_ Hi with #Hi'
  imodintro
  iexists L, i
  isplitr
  · ipureintro; exact h
  iframe HL Hi'
  iapply stableHist_floor (Γ.au mid) Γ.kv L₀ L i h.1
  iframe Hs HL Hi'

theorem readBridge_perm (γa γ : auth.AuthNames) (k : KVNames) (n : Nat)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (key e : GoString) (op : auth.PermType)
    (err : GoInterface) :
    readBridge (GF := GF) γa γ k ∗ auth.permVerdictFrom (.on γa) n info key e op err ⊢
      |={⊤}=> auth.permVerdictFrom (.on γ) n info key e op err := by
  unfold readBridge auth.permVerdictFrom auth.recordedVFrom
  iintro ⟨⟨-, #Hst, -⟩, ⟨%i, %st, #Hi, %hi⟩, ⟨%j, %st', #Hj, %hj⟩,
    %v, ⟨⟨%a, #Ha, %ha⟩, ⟨%b, #Hb, %hb⟩, ⟨%c, #Hc, %hc⟩, %d, #Hd, %hd⟩, %hv⟩
  imod Hst $$ %i %st Hi with #Hi'
  imod Hst $$ %j %st' Hj with #Hj'
  imod Hst $$ %a %_ Ha with #Ha'
  imod Hst $$ %b %_ Hb with #Hb'
  imod Hst $$ %c %_ Hc with #Hc'
  imod Hst $$ %d %_ Hd with #Hd'
  imodintro
  isplitr
  · iexists i, st; iframe Hi'; ipureintro; exact hi
  isplitr
  · iexists j, st'; iframe Hj'; ipureintro; exact hj
  iexists v
  isplitr
  · isplitr
    · iexists a; iframe Ha'; ipureintro; exact ha
    isplitr
    · iexists b; iframe Hb'; ipureintro; exact hb
    isplitr
    · iexists c; iframe Hc'; ipureintro; exact hc
    iexists d; iframe Hd'; ipureintro; exact hd
  ipureintro; exact hv

theorem readBridge_verdicts (γa γ : auth.AuthNames) (k : KVNames) (n : Nat)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (L : List apply.Perm3) :
    readBridge (GF := GF) γa γ k ∗ apply.verdictsFrom (.on γa) n info L ⊢
      |={⊤}=> apply.verdictsFrom (.on γ) n info L := by
  induction L with
  | nil => iintro -; imodintro; iapply apply.verdictsFrom_nil
  | cons x L ih =>
    unfold apply.verdictsFrom at *
    iintro ⟨#Hb, H⟩
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H⟩
    imod readBridge_perm γa γ k n info x.1 x.2.1 x.2.2 GoInterface.nil $$ [H1] with H1
    · iframe Hb H1
    imod ih $$ [H] with H
    · iframe Hb H
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H1 H

theorem readBridge_range (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (L₀ : List EntryModel) (tok : Option GoString) (o : OpFull) :
    readBridge (GF := GF) γa (Γ.au mid) Γ.kv ∗ notCrashed ∗
      rangeAuthedV (memberView Γ γa) mid L₀ tok o ⊢
      |={⊤}=> notCrashed ∗ rangeAuthedV Γ mid L₀ tok o := by
  unfold rangeAuthedV apply.rangeClassFrom auth.authPubLbM
  iintro ⟨#Hb, Hnc, %info, %m, ⟨%e, %he, #Hp⟩, #Hbind, #Hlb, Hfl⟩
  ihave #Hb' := Hb
  iunfold readBridge at Hb'
  icases Hb' with ⟨-, -, #Hpub⟩
  imod Hpub $$ %m [Hnc] with ⟨Hnc, #Hlb'⟩
  · iframe Hnc; iExactEq Hlb; rfl
  imod readBridge_perm γa (Γ.au mid) Γ.kv m info o.key e .read GoInterface.nil $$ [Hb Hp] with #Hp'
  · iframe Hb; iExactEq Hp; rfl
  ihave Hfl' : |={⊤}=> (if o.base.serializable then iprop(True)
      else iprop(authFloorV Γ mid L₀ m ∗ readPermV Γ L₀ info o)) $$ [Hfl]
  · cases hs : o.base.serializable
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hfl with ⟨#Hfl, #Hperm⟩
      imod readBridge_floor Γ mid γa L₀ m $$ [Hb Hfl] with #Hfl'
      · iframe Hb Hfl
      imodintro; iframe Hfl'; iExactEq Hperm; rfl
    · simp only [↓reduceIte]; imodintro; itrivial
  imod Hfl' with Hfl'
  imodintro; iframe Hnc
  iexists info, m
  iframe Hlb' Hfl'
  isplitr
  · iexists e; iframe Hp'; ipureintro; exact he
  iExactEq Hbind; rfl

theorem readBridge_txn (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (L₀ : List EntryModel) (tok : Option GoString) (t : TxnModel) :
    readBridge (GF := GF) γa (Γ.au mid) Γ.kv ∗ notCrashed ∗
      txnAuthVOn (memberView Γ γa) mid L₀ tok t ⊢
      |={⊤}=> notCrashed ∗ txnAuthVOn Γ mid L₀ tok t := by
  unfold txnAuthVOn
  cases hro : txn.txnReadonly t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨-, Hnc, H⟩; imodintro; iframe Hnc; iExactEq H; rfl
  simp only [↓reduceIte]
  unfold txnAuthedV txnClassFrom auth.authPubLbM
  iintro ⟨#Hb, Hnc, %info, %m, ⟨%tw, %L, %ht, #Hv⟩, #Hbind, #Hlb, Hfl⟩
  ihave #Hb' := Hb
  iunfold readBridge at Hb'
  icases Hb' with ⟨-, -, #Hpub⟩
  imod Hpub $$ %m [Hnc] with ⟨Hnc, #Hlb'⟩
  · iframe Hnc; iExactEq Hlb; rfl
  imod readBridge_verdicts γa (Γ.au mid) Γ.kv m info L $$ [Hb Hv] with #Hv'
  · iframe Hb; iExactEq Hv; rfl
  ihave Hfl' : |={⊤}=> (if txn.txnServedLocally t then iprop(True)
      else authFloorV Γ mid L₀ m) $$ [Hfl]
  · cases hs : txn.txnServedLocally t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      iapply readBridge_floor Γ mid γa L₀ m
      iframe Hb Hfl
    · simp only [↓reduceIte]; imodintro; itrivial
  imod Hfl' with Hfl'
  imodintro; iframe Hnc
  iexists info, m
  iframe Hlb' Hfl'
  isplitr
  · iexists tw, L; iframe Hv'; ipureintro; exact ht
  iExactEq Hbind; rfl


theorem etcdRangeSpecVOn_local (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (md : GrpcMd) (o : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) :
    readBridge γa (Γ.au mid) Γ.kv ∗ etcdRangeSpecVOn Γ mid md o Φ Ψe ⊢
      etcdRangeSpecVOn (memberView Γ γa) mid md o (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  unfold etcdRangeSpecVOn memberView
  iintro ⟨#Hb, %Q, %L₀, #HL0, #HΨe, Hau, Hk⟩
  iexists Q, L₀
  iframe HL0 Hau
  isplitr
  · iintro !> %d Hw
    iapply HΨe
    iExactEq Hw; rfl
  iintro %m Hs Ha Hnc
  imod readBridge_range Γ mid γa L₀ _ o $$ [Ha Hnc] with ⟨Hnc, Ha⟩
  · iframe Hb Hnc; iExactEq Ha; rfl
  imodintro; iframe Hnc
  iapply Hk $$ Hs Ha

theorem etcdTxnSpecVOn_local (Γ : DistView) (mid : w64) (γa : auth.AuthNames)
    (md : GrpcMd) (t : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF) :
    readBridge γa (Γ.au mid) Γ.kv ∗ etcdTxnSpecVOn Γ mid md t Φ Ψe ⊢
      etcdTxnSpecVOn (memberView Γ γa) mid md t (fun m => iprop(|NC={⊤}=> Φ m)) Ψe := by
  unfold etcdTxnSpecVOn memberView
  iintro ⟨#Hb, #HΨe, %Hin, %Q, %L₀, #HL0, Hau, Hk⟩
  iframe HΨe
  isplitr
  · ipureintro; exact Hin
  iexists Q, L₀
  iframe HL0 Hau
  iintro %m Hs Ha Hnc
  imod readBridge_txn Γ mid γa L₀ _ t $$ [Ha Hnc] with ⟨Hnc, Ha⟩
  · iframe Hb Hnc; iExactEq Ha; rfl
  imodintro; iframe Hnc
  iapply Hk $$ Hs Ha

def readMember (T : IProp GF) (s : Loc) (E : apply.AEnv GF) (r : ReadNames)
    (Γ : DistView) (mid : w64) (γa : auth.AuthNames) : IProp GF :=
  iprop(stableHist (Γ.au mid) Γ.kv ∗ floorLive (Γ.au mid) Γ.kv γa ∗
    memberWV T (memberView Γ γa) mid ∗ isServerReadM r.kv.au s E r)

instance readMember_persistent (T : IProp GF) [Persistent T] (s : Loc) (E : apply.AEnv GF)
    (r : ReadNames) (Γ : DistView) (mid : w64) (γa : auth.AuthNames) :
    Persistent (readMember T s E r Γ mid γa) := by unfold readMember memberWV; infer_instance

theorem etcdRangeSpecVOn_live (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (cid mid mid' : w64) (Γ : DistView)
    (γa : auth.AuthNames) (hM : E.authMode = .on γa) (hau : r.kv.au = true)
    (hk : kvCongr r.kv Γ.kv) (hh : r.kv.hist = Γ.kv.hist) (hr : r.raft.raft.log = Γ.kv.rlog) :
    ∀ md o Φ Ψe, readMember T s E r Γ mid γa ∗ etcdRangeSpecVOn Γ mid md o Φ Ψe ⊢
      |={⊤}=> client.etcdRangeSpecOnWhyW T E r cid mid' md o (fun m => iprop(|={⊤}=> |NC={⊤}=> Φ m))
        (fun d => iprop(|={⊤}=> Ψe d)) := by
  intro md o Φ Ψe
  unfold readMember
  iintro ⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, Hspec⟩
  imod readBridge_of_live s E r γa (Γ.au mid) Γ.kv hM hk hr hau $$ [Hs Hl Hrd] with #Hb
  · iframe Hs Hl Hrd
  rw [hau]
  iapply etcdRangeSpecVOn_M' hrb T s E r cid mid' (memberView Γ γa) hM hk hh hr md o _ Ψe
  rw [show memberWV T (memberView Γ γa) mid' = memberWV T (memberView Γ γa) mid from rfl,
      show etcdRangeSpecVOn (GF := GF) (memberView Γ γa) mid' =
        etcdRangeSpecVOn (memberView Γ γa) mid from rfl]
  iframe Hw Hrd
  iapply etcdRangeSpecVOn_local Γ mid γa md o Φ Ψe
  iframe Hb Hspec

theorem etcdTxnSpecVOn_live (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (r : ReadNames) (cid mid mid' : w64) (Γ : DistView)
    (γa : auth.AuthNames) (hM : E.authMode = .on γa) (hau : r.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hkr : kvCongr r.kv Γ.kv) (hhr : r.kv.hist = Γ.kv.hist) (hrr : r.raft.raft.log = Γ.kv.rlog) :
    ∀ md t Φ Ψe, readMember T s E r Γ mid γa ∗ etcdTxnSpecVOn Γ mid md t Φ Ψe ⊢
      |={⊤}=> client.etcdTxnSpecOnW T E ρ r cid mid' md t (fun m => iprop(|={⊤}=> |NC={⊤}=> Φ m)) Ψe := by
  intro md t Φ Ψe
  unfold readMember
  iintro ⟨⟨#Hs, #Hl, #Hw, #Hrd⟩, Hspec⟩
  imod readBridge_of_live s E r γa (Γ.au mid) Γ.kv hM hkr hrr hau $$ [Hs Hl Hrd] with #Hb
  · iframe Hs Hl Hrd
  rw [hau]
  iapply etcdTxnSpecVOn_M' hrb T s E ρ r cid mid' (memberView Γ γa) hM hk hh hr hkr hhr hrr md t _ Ψe
  rw [show memberWV T (memberView Γ γa) mid' = memberWV T (memberView Γ γa) mid from rfl,
      show etcdTxnSpecVOn (GF := GF) (memberView Γ γa) mid' =
        etcdTxnSpecVOn (memberView Γ γa) mid from rfl]
  iframe Hw Hrd
  iapply etcdTxnSpecVOn_local Γ mid γa md t Φ Ψe
  iframe Hb Hspec

/-- At the last step of a successful unary call the server can use its crash
token to publish the bound. Failed calls need no publication; with `eu`, the error's continuation is under an update
(a refusal's reason, converted to the view). -/
theorem grpcRunOkMd_live {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (P : IProp GF) [Persistent P] (S S' : GrpcSpecMd Req Rep) (eu : Bool)
    (h : ∀ md m Φ Ψe, P ∗ S' md m Φ Ψe ⊢ |={⊤}=> S md m (fun x => iprop(|={⊤}=> |NC={⊤}=> Φ x))
      (if eu then fun d => iprop(|={⊤}=> Ψe d) else Ψe)) :
    P ∗ grpcRunOkMd mh srv ics S ⊢ grpcRunOkMd mh srv ics S' := by
  iintro ⟨#HP, #Hm⟩
  unfold grpcRunOkMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, H⟩
  imod h md m Φ Ψe $$ [H] with H
  · iframe HP H
  iapply wp_ncfupd_post _ _ rfl
  iapply Hm $$ %m %(fun x => iprop(|={⊤}=> |NC={⊤}=> Φ x))
    %(if eu then fun d => iprop(|={⊤}=> Ψe d) else Ψe) %ci %cd %dec %ui
    [HT Hlc Hctx Hrc Hd Hch H]
  · iframe HT Hlc Hctx Hrc Hd Hch
    iunfold grpcSpecAt; iexists md; iframe Hmd H
  inext
  iintro %resp %err ⟨HT, Hout, He, #Hse⟩ Hnc
  ihave He : iprop(|={⊤}=> handlerErrOut Ψe err) $$ [He]
  · cases eu <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · imodintro; iexact He
    iunfold handlerErrOut
    iunfold handlerErrOut at He
    icases He with ⟨%d, Hd, H⟩
    by_cases he : err ≠ GoInterface.nil ∧ d ∈ handlerDescs
    · imod H $$ %he with H
      imodintro; iexists d; iframe Hd; iintro -; iexact H
    imodintro; iexists d; iframe Hd; iintro %h; contradiction
  imod He with He
  by_cases he : err = GoInterface.nil
  · icases Hout $$ %he with ⟨%l, %m', %hresp, Hsend, HΦ⟩
    imod HΦ with HΦ
    imod HΦ $$ Hnc with ⟨Hnc, HΦ⟩
    imodintro; iframe Hnc
    iapply HΨ
    iframe HT He Hse
    iintro -
    iexists l, m'; iframe Hsend HΦ; ipureintro; exact hresp
  · imodintro; iframe Hnc
    iapply HΨ
    iframe HT He Hse
    iintro %h; contradiction

theorem rangeRun_live (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (s : Loc) (E : apply.AEnv GF) (r : ReadNames) (cid mid mid' : w64) (Γ : DistView)
    (γa : auth.AuthNames) (hM : E.authMode = .on γa) (hau : r.kv.au = true)
    (hk : kvCongr r.kv Γ.kv) (hh : r.kv.hist = Γ.kv.hist) (hr : r.raft.raft.log = Γ.kv.rlog)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    readMember T s E r Γ mid γa ∗
      grpcRunOkMd mh srv ics (client.etcdRangeSpecOnWhy T E r cid mid') ⊢
      grpcRunOkMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) mh srv ics (etcdRangeSpecVOn Γ mid) :=
  grpcRunOkMd_live mh srv ics _ _ _ true
    (etcdRangeSpecVOn_live hrb T s E r cid mid mid' Γ γa hM hau hk hh hr)

theorem txnRun_live (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T]
    (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (r : ReadNames) (cid mid mid' : w64) (Γ : DistView)
    (γa : auth.AuthNames) (hM : E.authMode = .on γa) (hau : r.kv.au = true)
    (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist) (hr : ρ.raft.raft.log = Γ.kv.rlog)
    (hkr : kvCongr r.kv Γ.kv) (hhr : r.kv.hist = Γ.kv.hist) (hrr : r.raft.raft.log = Γ.kv.rlog)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) :
    readMember T s E r Γ mid γa ∗
      grpcRunOkMd mh srv ics (client.etcdTxnSpecOn T E ρ r cid mid') ⊢
      grpcRunOkMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) mh srv ics (etcdTxnSpecVOn Γ mid) :=
  grpcRunOkMd_live mh srv ics _ _ _ false
    (etcdTxnSpecVOn_live hrb T s E ρ r cid mid mid' Γ γa hM hau hk hh hr hkr hhr hrr)

end Perennial.EtcdGrove.etcd_dist.authon
