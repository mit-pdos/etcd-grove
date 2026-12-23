/- TxnRequestToOp maps all three arrays in order. The two request arrays
use the same converter, one transaction level below the current call. -/
module

public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.requestOpToOp
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnRequestToOp
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnPrefix
public import Proof.go_etcd_io.etcd.client.v3.namespace.RangeLoop
public import Spec.go_etcd_io.etcd.client.v3.FromCompare
public import Spec.go_etcd_io.etcd.client.v3.OpTxn

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

attribute [-instance] pure_wp_slice_for_range

-- All three loops read one pointer from a frozen input slice, call the
-- matching converter, then write one new element at the same index.
set_option hygiene false in
local macro "convertOne" src:ident ps:ident xs:ident dst:ident fn:ident rel:ident : tactic =>
  `(tactic| (
    have hj : j < ($ps).length := (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨x, hx⟩ : ∃ x, ($xs)[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hx := Hinput $$ %j %p %x %hp %hx
    ihave %Hlen := ownSlice_len _ _ _ $$ Hout
    simp only [List.length_append, List.length_replicate] at Hlen
    have hb : 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z ($src).len := by
      constructor <;> word
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    wp_auto
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index $src (sint.Z (W64 (j : Int))) $ps DFrac.discard p hb.1 $$ [] as -
    · iframe Hin; ipureintro; rw [hsj]; exact hp
    wp_apply ($fn p x) $$ [] as %v #Hv
    · iframe #
    (try wp_auto)
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z ($dst).len
      from ⟨hb.1, by word⟩)]
    wp_apply wp_store_slice_index $$ [Hout] as Hout
    · iframe Hout; ipureintro
      exact ⟨hb.1, by simp only [List.length_append, List.length_replicate]; word⟩
    (try wp_auto)
    rw [hsj, ← hv, set_length_append_replicate_pos vs _ _ v (by omega)] at *
    isplitr
    · ipureintro; rfl
    isplitl [Hi Hdst Hr Hout]
    · iexists _, vs ++ [v]
      rw [Nat.sub_add_eq]
      iframe
      isplitr
      · ipureintro; simp
      iapply filled_snoc $rel vs $xs v x hx
      iframe Hold
      try iunfold forwarded
      iexact Hv
    iexact Hin))

private theorem TxnRequestToOp.wp_proofStep
    (hCmp : FromCompare.spec (GF := GF) (hG := hG))
    (hOpTxn : OpTxn.spec (GF := GF) (hG := hG))
    (n : Nat) (hReq : requestOpToOp.spec (GF := GF) (hG := hG) n) :
    TxnRequestToOp.spec (GF := GF) (hG := hG) (n + 1) := by
  intro r cs ts es
  wp_start as #Hr
  iunfold txnAt at Hr
  icases Hr with ⟨-, %csl, %ssl, %fsl, %cps, %sps, %fps,
    #Hcf, #Hcs, #Hca, #Hsf, #Hss, #Hsa, #Hff, #Hfs, #Hfa⟩
  iunfold atEach at Hca
  iunfold atEach at Hsa
  iunfold atEach at Hfa
  icases Hca with ⟨%hc, #Hcmp⟩
  icases Hsa with ⟨%hs, #Hthen⟩
  icases Hfa with ⟨%hf, #Helse⟩
  ihave %Hcl := ownSlice_len _ _ _ $$ Hcs
  ihave %Hsl := ownSlice_len _ _ _ $$ Hss
  ihave %Hfl := ownSlice_len _ _ _ $$ Hfs
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_slice_make2 (V := go_etcd_io.etcd.client.v3.Cmp) csl.len as %cc ⟨Hcc, -⟩
  · ipureintro; exact Hcl.2
  try wp_auto
  wp_apply wp_slice_make2 (V := go_etcd_io.etcd.client.v3.Op) ssl.len as %st ⟨Hst, -⟩
  · ipureintro; exact Hsl.2
  try wp_auto
  wp_apply wp_slice_make2 (V := go_etcd_io.etcd.client.v3.Op) fsl.len as %fe ⟨Hfe, -⟩
  · ipureintro; exact Hfl.2
  try wp_auto
  rw [← Hcl.1]
  wp_apply (nsWp_slice_range_ro (V := Loc) _ csl cps DFrac.discard _
    (fun j => iprop(∃ (k : w64) (vs : List go_etcd_io.etcd.client.v3.Cmp),
      i_ptr ↦ k ∗ cmps_ptr ↦ cc ∗ r_ptr ↦ r ∗
      cc ↦* (vs ++ List.replicate (cps.length - j) (zero_val go_etcd_io.etcd.client.v3.Cmp)) ∗
      ⌜vs.length = j⌝ ∗ filled cmpAt vs cs))) $$ Hcs [i cmps r Hcc]
  · iexists _, []
    simp only [Nat.sub_zero, List.nil_append]
    iframe
    isplitr
    · ipureintro; rfl
    iapply filled_nil
  · imodintro
    iintro %j %p %hp ⟨%k, %vs, Hi, Hdst, Hr, Hout, %hv, #Hold⟩ #Hin
    ihave #Hinput := Hcmp
    convertOne csl cps cs cc hCmp cmpAt
  iintro ⟨%k, %vs, -, HcmpsPtr, HrPtr, Hout, %hv, #Hold⟩ -
  rw [Nat.sub_self, List.replicate_zero, List.append_nil]
  imod (ownSlice_persist _ _ _) $$ Hout with #Hout
  ihave #Hcmps : cmpsAt (GF := GF) cc cs $$ []
  · iunfold cmpsAt
    iexists vs
    iframe Hout
    isplitr
    · ipureintro; omega
    iunfold filled at Hold
    iexact Hold
  try wp_auto
  rw [← Hsl.1]
  wp_apply (nsWp_slice_range_ro (V := Loc) _ ssl sps DFrac.discard _
    (fun j => iprop(∃ (k : w64) (vs : List go_etcd_io.etcd.client.v3.Op),
      i_ptr ↦ k ∗ thenops_ptr ↦ st ∗ r_ptr ↦ r ∗
      st ↦* (vs ++ List.replicate (sps.length - j) (zero_val go_etcd_io.etcd.client.v3.Op)) ∗
      ⌜vs.length = j⌝ ∗ filled forwarded vs ts))) $$ Hss [i thenops HrPtr Hst]
  · iexists _, []
    simp only [Nat.sub_zero, List.nil_append]
    iframe
    isplitr
    · ipureintro; rfl
    iapply filled_nil
  · imodintro
    iintro %j %p %hp ⟨%k, %vs, Hi, Hdst, Hr, Hout, %hv, #Hold⟩ #Hin
    ihave #Hinput := Hthen
    convertOne ssl sps ts st hReq forwarded
  iintro ⟨%k, %vs, -, HthenPtr, HrPtr, Hout, %hv, #Hold⟩ -
  rw [Nat.sub_self, List.replicate_zero, List.append_nil]
  imod (ownSlice_persist _ _ _) $$ Hout with #Hout
  ihave #Hts : opsTAt (GF := GF) st (proxyOps ts) $$ []
  · iunfold opsTAt
    iexists vs
    iframe Hout
    iapply filled_ops vs ts (by omega) $$ Hold
  try wp_auto
  rw [← Hfl.1]
  wp_apply (nsWp_slice_range_ro (V := Loc) _ fsl fps DFrac.discard _
    (fun j => iprop(∃ (k : w64) (vs : List go_etcd_io.etcd.client.v3.Op),
      i_ptr ↦ k ∗ elseops_ptr ↦ fe ∗ r_ptr ↦ r ∗
      fe ↦* (vs ++ List.replicate (fps.length - j) (zero_val go_etcd_io.etcd.client.v3.Op)) ∗
      ⌜vs.length = j⌝ ∗ filled forwarded vs es))) $$ Hfs [i elseops HrPtr Hfe]
  · iexists _, []
    simp only [Nat.sub_zero, List.nil_append]
    iframe
    isplitr
    · ipureintro; rfl
    iapply filled_nil
  · imodintro
    iintro %j %p %hp ⟨%k, %vs, Hi, Hdst, Hr, Hout, %hv, #Hold⟩ #Hin
    ihave #Hinput := Helse
    convertOne fsl fps es fe hReq forwarded
  iintro ⟨%k, %vs, -, HelsePtr, HrPtr, Hout, %hv, #Hold⟩ -
  rw [Nat.sub_self, List.replicate_zero, List.append_nil]
  imod (ownSlice_persist _ _ _) $$ Hout with #Hout
  ihave #Hes : opsTAt (GF := GF) fe (proxyOps es) $$ []
  · iunfold opsTAt
    iexists vs
    iframe Hout
    iapply filled_ops vs es (by omega) $$ Hold
  try wp_auto
  wp_apply hOpTxn cc cs st fe $$ [$Hclient $Hcmps] as %v ⟨#Hfull, #Hcs', %heq⟩
  iapply HΦ
  iapply opTAtC_opTxn v cs st fe (proxyOps ts) (proxyOps es) heq
  iframe Hfull Hcs' Hts Hes

private theorem requestOpToOp.wp_proofStep
    (hRange : RangeRequestToOp.spec (GF := GF) (hG := hG))
    (hPut : PutRequestToOp.spec (GF := GF) (hG := hG))
    (hDel : DelRequestToOp.spec (GF := GF) (hG := hG))
    (n : Nat) (hTxn : TxnRequestToOp.spec (GF := GF) (hG := hG) n) :
    requestOpToOp.spec (GF := GF) (hG := hG) n := by
  intro p op
  wp_start as #Hp
  cases op
  case get o =>
    iunfold requestAt at Hp
    iunfold requestWith at Hp
    icases Hp with ⟨-, %w, %r, #Hreq, #Hwrap, #Hr⟩
    wp_auto
    ihave %hf : ⌜r ≠ null ∧ o.t = W64 1⌝ $$ []
    · iunfold rangeReqAt at Hr
      icases Hr with ⟨%hn, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_, %_,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %ho⟩
      ipureintro
      exact ⟨hn, by rw [ho]; rfl⟩
    wp_if_destruct
    · exact absurd rfl hf.1
    wp_apply hRange r o $$ [$Hr] as %v #Hv
    iapply HΦ
    simp only [proxyOp]
    iapply (opTAtC_leaf (GF := GF) v (proxyRange o)).2
    iframe Hv
    ipureintro
    change o.t ≠ W64 4
    rw [hf.2]
    decide
  case put o =>
    iunfold requestAt at Hp
    iunfold requestWith at Hp
    icases Hp with ⟨-, %w, %r, #Hreq, #Hwrap, #Hr⟩
    wp_auto
    ihave %hf : ⌜r ≠ null ∧ o.t = W64 2⌝ $$ []
    · iunfold putReqAt at Hr
      icases Hr with ⟨%hn, %_, %_, %_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, -, %ho⟩
      ipureintro
      exact ⟨hn, by rw [ho]; rfl⟩
    wp_if_destruct
    · exact absurd rfl hf.1
    wp_apply hPut r o $$ [$Hr] as %v #Hv
    iapply HΦ
    simp only [proxyOp]
    iapply (opTAtC_leaf (GF := GF) v o).2
    iframe Hv
    ipureintro
    rw [hf.2]
    decide
  case delete o =>
    iunfold requestAt at Hp
    iunfold requestWith at Hp
    icases Hp with ⟨-, %w, %r, #Hreq, #Hwrap, #Hr⟩
    wp_auto
    ihave %hf : ⌜r ≠ null ∧ o.t = W64 3⌝ $$ []
    · iunfold deleteReqAt at Hr
      icases Hr with ⟨%hn, %_, %_, %_, %_, %_, -, -, -, -, -, %ho⟩
      ipureintro
      exact ⟨hn, by rw [ho]; rfl⟩
    wp_if_destruct
    · exact absurd rfl hf.1
    wp_apply hDel r o $$ [$Hr] as %v #Hv
    iapply HΦ
    simp only [proxyOp]
    iapply (opTAtC_leaf (GF := GF) v o).2
    iframe Hv
    ipureintro
    rw [hf.2]
    decide
  case txn cs ts es =>
    iunfold requestAt at Hp
    iunfold requestWith at Hp
    icases Hp with ⟨-, %w, %r, #Hreq, #Hwrap, %hn, #Hr⟩
    wp_auto
    wp_if_destruct
    · exact absurd rfl hn
    wp_apply hTxn r cs ts es $$ [$Hr] as %v #Hv
    iapply HΦ
    simp only [proxyOp]
    iexact Hv

theorem TxnRequestToOp.wp_proof
    (hCmp : FromCompare.spec (GF := GF) (hG := hG))
    (hOpTxn : OpTxn.spec (GF := GF) (hG := hG))
    (hRange : RangeRequestToOp.spec (GF := GF) (hG := hG))
    (hPut : PutRequestToOp.spec (GF := GF) (hG := hG))
    (hDel : DelRequestToOp.spec (GF := GF) (hG := hG)) (n : Nat) :
    TxnRequestToOp.spec (GF := GF) (hG := hG) n := by
  induction n with
  | zero =>
    intro r cs ts es
    wp_start as #H
    iunfold txnAt at H
    iexfalso
    iexact H
  | succ n ih =>
    exact TxnRequestToOp.wp_proofStep hCmp hOpTxn n
      (requestOpToOp.wp_proofStep hRange hPut hDel n ih)

theorem requestOpToOp.wp_proof
    (hCmp : FromCompare.spec (GF := GF) (hG := hG))
    (hOpTxn : OpTxn.spec (GF := GF) (hG := hG))
    (hRange : RangeRequestToOp.spec (GF := GF) (hG := hG))
    (hPut : PutRequestToOp.spec (GF := GF) (hG := hG))
    (hDel : DelRequestToOp.spec (GF := GF) (hG := hG)) (n : Nat) :
    requestOpToOp.spec (GF := GF) (hG := hG) n :=
  requestOpToOp.wp_proofStep hRange hPut hDel n
    (TxnRequestToOp.wp_proof hCmp hOpTxn hRange hPut hDel n)

end Perennial.EtcdGrove.grpcproxy
end
