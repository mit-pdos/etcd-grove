package tracer

import (
	"time"

	"github.com/hashicorp/raft/examples/hraftnet/rpctransport"
)

// ReportMethod is the collector's net/rpc method that takes a Report (collector.Service).
const ReportMethod = "Collector.Report"

// RPCSender sends reports to the collector at a net/rpc address, on one connection (redialed
// after a failure), each resent until it is acknowledged: a lost request or a lost answer is
// resent, and the collector drops the duplicate.
type RPCSender struct {
	conn    *rpctransport.Conn
	timeout time.Duration
	retry   time.Duration
}

// NewRPCSender is a sender to the collector at addr: each call waits at most timeout for the
// dial and for the answer, and a failed call is resent after retry.
func NewRPCSender(addr string, timeout, retry time.Duration) *RPCSender {
	return &RPCSender{conn: rpctransport.NewConn(addr), timeout: timeout, retry: retry}
}

// Send delivers r, returning once the collector has acknowledged it (forever, if it never does:
// the node then makes no further step, which is no step the checker must explain).
func (s *RPCSender) Send(r *Report) {
	for {
		ack := new(Ack)
		if s.conn.Call(ReportMethod, r, ack, s.timeout) == rpctransport.CallOK {
			return
		}
		time.Sleep(s.retry)
	}
}
