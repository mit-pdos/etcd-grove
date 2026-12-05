// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package rafthttp

import (
	"io"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"go.uber.org/zap/zaptest"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/snap"
	"go.etcd.io/raft/v3/raftpb"
)

// slowSnapshot is the reader etcdserver.newSnapshotReaderCloser gives
// snap.NewMessage: the read end of a pipe whose writer streams the database
// snapshot. The writer here writes `prefix` bytes and then waits, as
// snapshot.WriteTo does while the backend is slow, until release is closed.
func slowSnapshot(prefix int, release <-chan struct{}) io.ReadCloser {
	pr, pw := io.Pipe()
	go func() {
		buf := make([]byte, 32*1024)
		for n := 0; n < prefix; n += len(buf) {
			if _, err := pw.Write(buf); err != nil {
				return
			}
		}
		<-release
		pw.CloseWithError(io.ErrUnexpectedEOF)
	}()
	return pr
}

func newTestSnapshotSender(t *testing.T, handlerCID types.ID) (*snapshotSender, func()) {
	r := &fakeRaft{}
	tr := &Transport{pipelineRt: &http.Transport{}, ClusterID: types.ID(1), Raft: r}
	h := newSnapshotHandler(tr, r, snap.New(zaptest.NewLogger(t), t.TempDir()), handlerCID)
	srv := httptest.NewServer(h)
	picker := mustNewURLPicker(t, []string{srv.URL})
	s := newSnapshotSender(tr, picker, types.ID(1), newPeerStatus(zaptest.NewLogger(t), types.ID(0), types.ID(1)))
	return s, srv.Close
}

func snapMsg() *raftpb.Message {
	return &raftpb.Message{Type: raftpb.MsgSnap.Enum(), To: new(uint64(1)), Snapshot: &raftpb.Snapshot{}}
}

// rounds is how many snapshots each test sends: the race detector flags the
// race in most rounds, not in all.
const rounds = 10

// TestSnapshotSendStopRacesBodyRead stops the peer (member removed, server
// shutting down) while a snapshot is being sent. send returns errStopped from
// post while net/http's write loop is still reading the request body, and its
// deferred merged.CloseWithError and body.Close close the snapshot reader
// concurrently with that Read. Run with -race.
func TestSnapshotSendStopRacesBodyRead(t *testing.T) {
	for i := 0; i < rounds; i++ {
		sendAndStop(t)
	}
}

func sendAndStop(t *testing.T) {
	s, closeSrv := newTestSnapshotSender(t, types.ID(1))
	defer closeSrv()

	release := make(chan struct{})
	defer close(release)
	m := snap.NewMessage(snapMsg(), slowSnapshot(64*1024, release), 1<<20)

	done := make(chan struct{})
	go func() {
		defer close(done)
		s.send(m)
	}()

	// Let the transport's write loop send the envelope and the first bytes
	// and block reading the rest of the snapshot.
	time.Sleep(100 * time.Millisecond)
	s.stop()

	select {
	case <-done:
	case <-time.After(5 * time.Second):
		t.Fatal("send did not return after stop")
	}
	if ok := <-m.CloseNotify(); ok {
		t.Fatal("stopped send reported success")
	}
}

// TestSnapshotSendEarlyResponseRacesBodyRead sends a snapshot to a peer that
// answers before reading the whole body (here a cluster ID mismatch, 412; a
// receiver whose disk write fails answers 500 the same way). RoundTrip returns
// the response while net/http's write loop is still reading the request body,
// and send's deferred merged.CloseWithError and body.Close close the snapshot
// reader concurrently with that Read. Run with -race.
func TestSnapshotSendEarlyResponseRacesBodyRead(t *testing.T) {
	for i := 0; i < rounds; i++ {
		sendRejected(t)
	}
}

func sendRejected(t *testing.T) {
	s, closeSrv := newTestSnapshotSender(t, types.ID(2))
	defer closeSrv()
	defer s.stop()

	release := make(chan struct{})
	defer close(release)
	// A little more than the 256 KiB net/http's server reads of an unread
	// body before it answers, so that the rest fits in the socket buffers and
	// the write loop is left waiting on the snapshot, not on the socket.
	m := snap.NewMessage(snapMsg(), slowSnapshot(320*1024, release), 4<<20)

	done := make(chan struct{})
	go func() {
		defer close(done)
		s.send(m)
	}()

	select {
	case <-done:
	case <-time.After(5 * time.Second):
		t.Fatal("send did not return after the peer's answer")
	}
	if ok := <-m.CloseNotify(); ok {
		t.Fatal("rejected send reported success")
	}
}
