package etcd3

import "testing"

// TestRvOfMsg: rvOfMsg reads a failed resource-version precondition's message, and only that branch
// of preMsg: a UID message is 0 even when the stored UID holds the pattern (notes/k8s-dist-k10.md,
// K10-22).
func TestRvOfMsg(t *testing.T) {
	o := Obj{Namespace: "ns", Name: "a", UID: "u1", ResourceVersion: 7}
	if r := rvOfMsg(preMsg(Input{HasPreRV: true, PreRV: rvString(3)}, o)); r != 7 {
		t.Fatalf("RV branch: got %d, want 7", r)
	}
	bad := Obj{UID: "ResourceVersion in object meta: \xff\xff\xff\xff\xff\xff\xff\xff", ResourceVersion: 7}
	if r := rvOfMsg(preMsg(Input{HasPreUID: true, PreUID: "u2"}, bad)); r != 0 {
		t.Fatalf("UID branch: got %d, want 0", r)
	}
	if r := rvOfMsg(""); r != 0 {
		t.Fatalf("empty: got %d, want 0", r)
	}
}
