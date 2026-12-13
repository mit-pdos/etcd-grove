package chord

import (
	"fmt"
	"log"
	"net"
	"sync"
	"sync/atomic"
	"time"
)

/*
TCPTransport provides a TCP based Chord transport layer. This allows Chord
to be implemented over a network, instead of only using the LocalTransport. It is
meant to be a simple implementation, optimizing for simplicity instead of performance.
A request and its reply are each one frame, in the wire format of codec.go (the fork's; upstream
encoded them with gob).

Internally, there is 1 Goroutine listening for inbound connections, 1 Goroutine PER
inbound connection.
*/
type TCPTransport struct {
	sock     *net.TCPListener
	timeout  time.Duration
	maxIdle  time.Duration
	lock     sync.RWMutex
	local    map[string]*localRPC
	inbound  map[*net.TCPConn]struct{}
	poolLock sync.Mutex
	pool     map[string][]*tcpOutConn
	shutdown int32
}

type tcpOutConn struct {
	host string
	sock *net.TCPConn
	used time.Time
}

const (
	tcpPing = iota
	tcpListReq
	tcpGetPredReq
	tcpNotifyReq
	tcpFindSucReq
	tcpClearPredReq
	tcpSkipSucReq
)

// Creates a new TCP transport on the given listen address with the
// configured timeout duration.
func InitTCPTransport(listen string, timeout time.Duration) (*TCPTransport, error) {
	// Try to start the listener
	sock, err := net.Listen("tcp", listen)
	if err != nil {
		return nil, err
	}

	// allocate maps
	local := make(map[string]*localRPC)
	inbound := make(map[*net.TCPConn]struct{})
	pool := make(map[string][]*tcpOutConn)

	// Maximum age of a connection
	maxIdle := time.Duration(300 * time.Second)

	// Setup the transport
	tcp := &TCPTransport{sock: sock.(*net.TCPListener),
		timeout: timeout,
		maxIdle: maxIdle,
		local:   local,
		inbound: inbound,
		pool:    pool}

	// Listen for connections
	go tcp.listen()

	// Reap old connections
	go tcp.reapOld()

	// Done
	return tcp, nil
}

// Checks for a local vnode
func (t *TCPTransport) get(vn *Vnode) (VnodeRPC, bool) {
	key := vn.String()
	t.lock.RLock()
	defer t.lock.RUnlock()
	w, ok := t.local[key]
	if ok {
		return w.obj, ok
	} else {
		return nil, ok
	}
}

// Gets an outbound connection to a host
func (t *TCPTransport) getConn(host string) (*tcpOutConn, error) {
	// Check if we have a conn cached
	var out *tcpOutConn
	t.poolLock.Lock()
	if atomic.LoadInt32(&t.shutdown) == 1 {
		t.poolLock.Unlock()
		return nil, fmt.Errorf("TCP transport is shutdown")
	}
	list, ok := t.pool[host]
	if ok && len(list) > 0 {
		out = list[len(list)-1]
		list = list[:len(list)-1]
		t.pool[host] = list
	}
	t.poolLock.Unlock()
	if out != nil {
		// Verify that the socket is valid. Might be closed.
		if _, err := out.sock.Read(nil); err == nil {
			return out, nil
		}
		out.sock.Close()
	}

	// Try to establish a connection
	conn, err := net.DialTimeout("tcp", host, t.timeout)
	if err != nil {
		return nil, err
	}

	// Setup the socket
	sock := conn.(*net.TCPConn)
	t.setupConn(sock)
	now := time.Now()

	// Wrap the sock
	out = &tcpOutConn{host: host, sock: sock, used: now}
	return out, nil
}

// Returns an outbound TCP connection to the pool
func (t *TCPTransport) returnConn(o *tcpOutConn) {
	// Update the last used time
	o.used = time.Now()

	// Push back into the pool
	t.poolLock.Lock()
	defer t.poolLock.Unlock()
	if atomic.LoadInt32(&t.shutdown) == 1 {
		o.sock.Close()
		return
	}
	list, _ := t.pool[o.host]
	t.pool[o.host] = append(list, o)
}

// Setup a connection
func (t *TCPTransport) setupConn(c *net.TCPConn) {
	c.SetNoDelay(true)
	c.SetKeepAlive(true)
}

// call sends the request body req to host and returns the reply's body, or an error, within
// t.timeout. (Upstream wrote each RPC's exchange out in full; the fork shares it.)
func (t *TCPTransport) call(host string, req []byte) ([]byte, error) {
	// Get a conn
	out, err := t.getConn(host)
	if err != nil {
		return nil, err
	}

	// Response channels
	respChan := make(chan []byte, 1)
	errChan := make(chan error, 1)

	go func() {
		// Send the request
		if err := writeFrame(out.sock, req); err != nil {
			out.sock.Close()
			errChan <- err
			return
		}

		// Read in the response
		resp, err := readFrame(out.sock)
		if err != nil {
			out.sock.Close()
			errChan <- err
			return
		}

		// Return the connection
		t.returnConn(out)
		respChan <- resp
	}()

	select {
	case <-time.After(t.timeout):
		return nil, fmt.Errorf("Command timed out!")
	case err := <-errChan:
		return nil, err
	case res := <-respChan:
		return res, nil
	}
}

// callVnodes makes a request whose reply is a list of vnodes.
func (t *TCPTransport) callVnodes(host string, req []byte) ([]*Vnode, error) {
	resp, err := t.call(host, req)
	if err != nil {
		return nil, err
	}
	d := newDecoder(resp)
	vns := d.getVnodes()
	rerr := d.getError()
	if !d.done() {
		return nil, errDecode
	}
	if rerr != nil {
		return nil, rerr
	}
	return vns, nil
}

// callNone makes a request whose reply is only an error.
func (t *TCPTransport) callNone(host string, req []byte) error {
	resp, err := t.call(host, req)
	if err != nil {
		return err
	}
	d := newDecoder(resp)
	rerr := d.getError()
	if !d.done() {
		return errDecode
	}
	return rerr
}

// Gets a list of the vnodes on the box
func (t *TCPTransport) ListVnodes(host string) ([]*Vnode, error) {
	req := putString(putInt(nil, tcpListReq), host)
	return t.callVnodes(host, req)
}

// Ping a Vnode, check for liveness
func (t *TCPTransport) Ping(vn *Vnode) (bool, error) {
	req := putVnode(putInt(nil, tcpPing), vn)
	resp, err := t.call(vn.Host, req)
	if err != nil {
		return false, err
	}
	d := newDecoder(resp)
	b := d.getBool()
	rerr := d.getError()
	if !d.done() {
		return false, errDecode
	}
	if rerr != nil {
		return false, rerr
	}
	return b, nil
}

// Request a nodes predecessor
func (t *TCPTransport) GetPredecessor(vn *Vnode) (*Vnode, error) {
	req := putVnode(putInt(nil, tcpGetPredReq), vn)
	resp, err := t.call(vn.Host, req)
	if err != nil {
		return nil, err
	}
	d := newDecoder(resp)
	pred := d.getVnode()
	rerr := d.getError()
	if !d.done() {
		return nil, errDecode
	}
	if rerr != nil {
		return nil, rerr
	}
	return pred, nil
}

// Notify our successor of ourselves
func (t *TCPTransport) Notify(target, self *Vnode) ([]*Vnode, error) {
	req := putVnode(putVnode(putInt(nil, tcpNotifyReq), target), self)
	return t.callVnodes(target.Host, req)
}

// Find a successor
func (t *TCPTransport) FindSuccessors(vn *Vnode, n int, k []byte) ([]*Vnode, error) {
	req := putBytes(putInt(putVnode(putInt(nil, tcpFindSucReq), vn), uint64(n)), k)
	return t.callVnodes(vn.Host, req)
}

// Clears a predecessor if it matches a given vnode. Used to leave.
func (t *TCPTransport) ClearPredecessor(target, self *Vnode) error {
	req := putVnode(putVnode(putInt(nil, tcpClearPredReq), target), self)
	return t.callNone(target.Host, req)
}

// Instructs a node to skip a given successor. Used to leave.
func (t *TCPTransport) SkipSuccessor(target, self *Vnode) error {
	req := putVnode(putVnode(putInt(nil, tcpSkipSucReq), target), self)
	return t.callNone(target.Host, req)
}

// Register for an RPC callbacks
func (t *TCPTransport) Register(v *Vnode, o VnodeRPC) {
	key := v.String()
	t.lock.Lock()
	t.local[key] = &localRPC{v, o}
	t.lock.Unlock()
}

// Shutdown the TCP transport
func (t *TCPTransport) Shutdown() {
	atomic.StoreInt32(&t.shutdown, 1)
	t.sock.Close()

	// Close all the inbound connections
	t.lock.RLock()
	for conn := range t.inbound {
		conn.Close()
	}
	t.lock.RUnlock()

	// Close all the outbound
	t.poolLock.Lock()
	for _, conns := range t.pool {
		for _, out := range conns {
			out.sock.Close()
		}
	}
	t.pool = nil
	t.poolLock.Unlock()
}

// Closes old outbound connections
func (t *TCPTransport) reapOld() {
	for {
		if atomic.LoadInt32(&t.shutdown) == 1 {
			return
		}
		time.Sleep(30 * time.Second)
		t.reapOnce()
	}
}

func (t *TCPTransport) reapOnce() {
	t.poolLock.Lock()
	defer t.poolLock.Unlock()
	for host, conns := range t.pool {
		max := len(conns)
		for i := 0; i < max; i++ {
			if time.Since(conns[i].used) > t.maxIdle {
				conns[i].sock.Close()
				conns[i], conns[max-1] = conns[max-1], nil
				max--
				i--
			}
		}
		// Trim any idle conns
		t.pool[host] = conns[:max]
	}
}

// Listens for inbound connections
func (t *TCPTransport) listen() {
	for {
		conn, err := t.sock.AcceptTCP()
		if err != nil {
			if atomic.LoadInt32(&t.shutdown) == 0 {
				fmt.Printf("[ERR] Error accepting TCP connection! %s", err)
				continue
			} else {
				return
			}
		}

		// Setup the conn
		t.setupConn(conn)

		// Register the inbound conn
		t.lock.Lock()
		t.inbound[conn] = struct{}{}
		t.lock.Unlock()

		// Start handler
		go t.handleConn(conn)
	}
}

// notFound is the error of a request for a vnode this transport does not have.
func notFound(vn *Vnode) error {
	if vn == nil {
		return fmt.Errorf("Target VN not found! Target nil")
	}
	return fmt.Errorf("Target VN not found! Target %s:%s", vn.Host, vn.String())
}

// lookup is the local vnode vn names (false for nil).
func (t *TCPTransport) lookup(vn *Vnode) (VnodeRPC, bool) {
	if vn == nil {
		return nil, false
	}
	return t.get(vn)
}

// Handles inbound TCP connections
func (t *TCPTransport) handleConn(conn *net.TCPConn) {
	// Defer the cleanup
	defer func() {
		t.lock.Lock()
		delete(t.inbound, conn)
		t.lock.Unlock()
		conn.Close()
	}()

	for {
		// Get the request
		body, err := readFrame(conn)
		if err != nil {
			if atomic.LoadInt32(&t.shutdown) == 0 && err.Error() != "EOF" {
				log.Printf("[ERR] Failed to read TCP request! Got %s", err)
			}
			return
		}
		d := newDecoder(body)
		reqType := d.getInt()

		// Read in the arguments and process request
		var resp []byte
		switch reqType {
		case tcpPing:
			vn := d.getVnode()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}

			// Generate a response
			_, ok := t.lookup(vn)
			if ok {
				resp = putError(putBool(nil, ok), nil)
			} else {
				resp = putError(putBool(nil, ok), notFound(vn))
			}

		case tcpListReq:
			d.getString()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}

			// Generate all the local clients
			t.lock.RLock()
			res := make([]*Vnode, 0, len(t.local))

			// Build list
			for _, v := range t.local {
				res = append(res, v.vnode)
			}
			t.lock.RUnlock()

			// Make response
			resp = putError(putVnodes(nil, trimSlice(res)), nil)

		case tcpGetPredReq:
			vn := d.getVnode()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}

			// Generate a response
			obj, ok := t.lookup(vn)
			if ok {
				node, err := obj.GetPredecessor()
				resp = putError(putVnode(nil, node), err)
			} else {
				resp = putError(putVnode(nil, nil), notFound(vn))
			}

		case tcpNotifyReq:
			target := d.getVnode()
			vn := d.getVnode()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}
			if target == nil {
				return
			}

			// Generate a response
			obj, ok := t.lookup(target)
			if ok {
				nodes, err := obj.Notify(vn)
				resp = putError(putVnodes(nil, trimSlice(nodes)), err)
			} else {
				resp = putError(putVnodes(nil, nil), notFound(target))
			}

		case tcpFindSucReq:
			target := d.getVnode()
			num := d.getInt()
			key := d.getBytes()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}

			// Generate a response
			obj, ok := t.lookup(target)
			if ok {
				nodes, err := obj.FindSuccessors(int(num), key)
				resp = putError(putVnodes(nil, trimSlice(nodes)), err)
			} else {
				resp = putError(putVnodes(nil, nil), notFound(target))
			}

		case tcpClearPredReq:
			target := d.getVnode()
			vn := d.getVnode()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}

			// Generate a response
			obj, ok := t.lookup(target)
			if ok {
				resp = putError(nil, obj.ClearPredecessor(vn))
			} else {
				resp = putError(nil, notFound(target))
			}

		case tcpSkipSucReq:
			target := d.getVnode()
			vn := d.getVnode()
			if !d.done() {
				log.Printf("[ERR] Failed to decode TCP body!")
				return
			}

			// Generate a response
			obj, ok := t.lookup(target)
			if ok {
				resp = putError(nil, obj.SkipSuccessor(vn))
			} else {
				resp = putError(nil, notFound(target))
			}

		default:
			log.Printf("[ERR] Unknown request type! Got %d", reqType)
			return
		}

		// Send the response
		if err := writeFrame(conn, resp); err != nil {
			log.Printf("[ERR] Failed to send TCP body! Got %s", err)
			return
		}
	}
}

// Trims the slice to remove nil elements
func trimSlice(vn []*Vnode) []*Vnode {
	if vn == nil {
		return vn
	}

	// Find a non-nil index (none in an empty or all-nil slice)
	idx := len(vn) - 1
	for idx >= 0 && vn[idx] == nil {
		idx--
	}
	return vn[:idx+1]
}
