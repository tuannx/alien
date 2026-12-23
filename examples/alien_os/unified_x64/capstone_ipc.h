/* Shared Capstone Wave-1 ABI constants, domain IDs, opcodes, error codes, and naturally aligned
 * IPC/syscall structs consumed by both the kernel (kcapstone.c) and the Wave-1 Ring-3 services. */
#ifndef ALIENOS_CAPSTONE_IPC_H
#define ALIENOS_CAPSTONE_IPC_H

#include <stdint.h>

/* ---- Canonical Policy Domain IDs (Section 2.1) ---- */
#define DOM_KERNEL 1u
#define DOM_INIT 2u
#define DOM_FILES 3u
#define DOM_ALIEN_PIC 6u
#define DOM_PROBE 9u
#define DOM_ALIEN_AI 13u
#define DOM_DISPLAY 14u
#define DOM_BLK_DRV 40u
#define DOM_NIC_DRV 46u

/* ---- Kernel-provisioned service endpoint CapTable slots (16..31) ---- */
#define CAP_EP_BLK_DRV 16u
#define CAP_EP_FILES 17u
#define CAP_EP_DISPLAY 18u
#define CAP_EP_NETBROKER 20u

/* ---- Typed OutcomeCode (Section 4.3) ---- */
#define OUTCOME_CLEAN_NONE 0u
#define OUTCOME_COMMITTED 1u
#define OUTCOME_SPENT_INDETERMINATE 2u
#define OUTCOME_ISSUED_INDETERMINATE 3u

/* ---- SYS_FLOOR_OP operations ---- */
#define FLOOR_OP_ADVANCE 1u

/* ---- SYS_CAP32_OP operations (Section 4.1) ---- */
#define CAP32_OP_TICKET_CREATE 0u
#define CAP32_OP_MINT 1u
#define CAP32_OP_REVOKE 2u
#define CAP32_OP_SNAPSHOT_EGRESS 3u
#define CAP32_OP_SPACE_MUT_BEGIN 4u
#define CAP32_OP_SPACE_MUT_END 5u
#define CAP32_OP_SPACE_MUT_RECOVER 6u
#define CAP32_OP_SNAPSHOT_SPACE_EPOCH 7u
#define CAP32_OP_STORE_FENCE                                                                       \
  8u /* Files only: latch the kernel store fence (all Spaces odd + needs-reconcile) */
#define CAP32_OP_TICKET_PROV                                                                       \
  9u /* Files only: kernel-authenticated admission snapshot of a live client ticket */
#define CAP32_OP_POLICY_INFO                                                                       \
  10u /* Files only: signed AOSP1 / AOSBS1 digests and policy version                              \
       */
#define CAP32_OP_SPACE_MUT_PLAN                                                                    \
  11u /* Files only: BEGIN of a ticketed client publication (aux = struct afs_mut_plan VA) */
/* SPACE_MUT_BEGIN / END / RECOVER Space-set form: arg = CAP32_SPACE_SET | (bit sid for sid
 * in 1..3). BEGIN is the maintenance reservation (aux 0: mount repair, compaction); a client
 * mutation reserves through SPACE_MUT_PLAN. END takes the committed AOSB.sb_seq in aux (0 = clean
 * abort). */
#define CAP32_SPACE_SET 0x100u
#define CAP32_SPACES_ALL (CAP32_SPACE_SET | 14u)

/* Files reply policy descriptor (R8 of a Files reply send): valid bit, opcode echo, effective
 * class, foreign origin and object_sinks & grant_sinks folded over the whole visible projection.
 * Zero on error replies and non-read opcodes. */
#define AFS_DESC_VALID (1ull << 63)
extern uint64_t afs_desc(uint16_t op, uint32_t cls, uint32_t foreign, uint32_t sinks);

struct afs_ticket_prov {
  uint32_t caller_id;
  uint32_t space_id;
  uint64_t caller_gen;
  uint64_t dom_hwm;
  uint64_t dom_fhwm;
  uint64_t dom_sinks_ceil;
  uint64_t space_epoch;
  uint64_t store_gen;
  uint64_t grant_ver;
};

/* SPACE_MUT_PLAN request: the live mutation ticket, the request bytes and base state the plan was
 * built on, the authorized object policy transition and the exact immutable success reply that END
 * binds to the ticket. */
struct afs_mut_plan {
  uint64_t rtok; /* live mutation ticket addressed to this Files generation */
  uint64_t
      base_store_gen; /* committed AOSB.sb_seq the plan was built on (END must install base + 1) */
  uint32_t grant_ver; /* signed policy version Files authorized against */
  uint16_t opcode;    /* ticket opcode */
  uint8_t new_cls;    /* published object class (create / write), else 0 */
  uint8_t new_fgn;    /* published foreign-origin flag (create / write), else 0 */
  uint8_t new_sinks;  /* published object sinks (create / write), else 0 */
  uint8_t res0;
  uint16_t rep_len; /* staged success reply payload length (<= 48) */
  uint32_t res1;
  uint8_t req_digest[32]; /* sha256 of the request payload */
  uint8_t
      base_root[32]; /* committed Space-3 root the plan was built on (the kernel's retained root) */
  uint8_t new_root[32]; /* Space-3 root END installs (equal to base_root for snapshot operations) */
  uint8_t rep[48];      /* staged success reply payload */
};

struct afs_policy_info {
  uint32_t version;
  uint32_t grants;
  uint8_t aosp1[32];
  uint8_t aosbs1[32];
};

/* ---- Canonical 28-code wire IPC error registry (1-based index into lib/os/sys.aln err-codes) ----
 */
#define CAP_ERR_OK 0u
#define CAP_ERR_ARG 1u
#define CAP_ERR_RIGHTS 3u
#define CAP_ERR_REVOKED 4u
#define CAP_ERR_STALE 5u
#define CAP_ERR_STATE 7u
#define CAP_ERR_PERM 9u
#define CAP_ERR_ENOENT 10u
#define CAP_ERR_EXIST 11u
#define CAP_ERR_QUOTA 13u
#define CAP_ERR_RO 14u
#define CAP_ERR_DST 16u
#define CAP_ERR_SIZE 17u
#define CAP_ERR_LIMIT 18u
#define CAP_ERR_NOSYS 19u
#define CAP_ERR_CORRUPT 21u
#define CAP_ERR_DEV_FAULT 24u
#define CAP_ERR_DEV_TIMEOUT 25u
#define CAP_ERR_NET_RESET 26u
#define CAP_ERR_NET_TIMEOUT 27u
#define CAP_ERR_NET_PROTO 28u

/* ---- Closed service opcode registry (Section 4.2) ---- */
#define OP_BLK_PING 0x00ffu
#define OP_FS_STAT 0x0100u
#define OP_FS_READ 0x0101u
#define OP_FS_CREATE 0x0102u
#define OP_FS_WRITE 0x0103u
#define OP_FS_LIST 0x0104u
#define OP_FS_BROKER_FETCH 0x0105u
#define OP_FS_PICKER_LIST 0x0106u
#define OP_FS_DELETE 0x0107u
#define OP_FS_ATTACH_KEYSTORE                                                                      \
  0x0107u /* V2.1 bootstrap only: DOM_INIT -> DOM_FILES while ready_ver == 0 (8 B cap) */
#define OP_FS_SNAP_CREATE 0x0108u
#define OP_FS_SNAP_DELETE 0x0109u
#define OP_FS_SNAP_READ 0x010au
#define OP_UI_SUBMIT_DL 0x0200u
#define OP_UI_CONSENT_REQ 0x0201u
#define OP_UI_CONSENT_TICKET_NOTIFY 0x0202u
#define OP_UI_POLL_GESTURE 0x0203u
#define OP_NET_UDP_DIAL_SEND 0x0300u
#define OP_NET_CONSENT_UDP_SEND 0x0301u
#define OP_NET_RECV 0x0302u
#define OP_BLK_READ_4K 0x0400u
#define OP_BLK_WRITE_4K 0x0401u
#define OP_BLK_FLUSH 0x0402u
#define OP_NIC_TX_RX_CTRL 0x0403u

/* ---- IPC msg word flags & bit helpers ---- */
#define IPC_MSG_IS_REPLY (1ull << 62)
#define IPC_FLAG_RAW_4K 1u
#define IPC_FLAG_ONEWAY 2u

extern uint64_t cap_msg_req_env(uint16_t op, uint16_t payload_len, uint16_t req_tag);
extern uint64_t cap_msg_rep_env(uint16_t op, uint16_t err_code, uint16_t payload_len,
                                uint16_t req_tag);
extern uint64_t cap_msg_blk_raw_req(uint16_t op, uint32_t lba30);
extern uint64_t cap_msg_blk_rep(uint16_t op, uint16_t err_code, uint32_t raw_flag,
                                uint32_t outcome);

/* ---- SYS_DOM_IDENT (136 B) & SYS_SVC_READY (104 B) structs ---- */
struct dom_ident_dep {
  uint32_t dep_dom_id;
  uint32_t res;
  uint64_t dep_dom_gen;
  uint64_t dep_ready_ver;
};
struct dom_ident_out {
  uint64_t boot_id;
  uint64_t dom_id;
  uint64_t dom_gen;
  uint64_t ready_ver;
  uint32_t dep_count;
  uint32_t res;
  struct dom_ident_dep deps[4];
};
struct svc_ready_obs {
  uint32_t dep_count;
  uint32_t res;
  struct dom_ident_dep deps[4];
};

/* ---- Naturally aligned 72-byte moved-page IPC envelope header ---- */
#define CAP_IPC_MAGIC_LE 0x3143504943534f41ull /* "AOSCIPC1" */
struct cap_ipc_env {
  uint64_t magic;
  uint16_t version;
  uint16_t opcode;
  uint16_t err_code;
  uint16_t flags;
  uint32_t src_dom_id;
  uint32_t reserved2;
  uint64_t src_dom_gen;
  uint64_t cap32_handle;
  uint64_t arg0;
  uint64_t arg1;
  uint64_t arg2;
  uint64_t arg3;
};

/* ---- Wave-2 SYS_CAP32_OP & SYS_INP_RECV naturally aligned ABI structs (Section 4.1) ---- */
struct consent_ticket_req {
  uint32_t req_dom_id;             /* 0..3 */
  uint32_t owner_dom_id;           /* 4..7 (=3) */
  uint64_t req_dom_gen;            /* 8..15 */
  uint64_t space_id;               /* 16..23 */
  uint64_t obj_id;                 /* 24..31 */
  uint64_t obj_ver;                /* 32..39 */
  uint64_t expiry_ms;              /* 40..47 */
  uint64_t presented_egress_epoch; /* 48..55 */
  uint32_t obj_meta_epoch;         /* 56..59 */
  uint32_t sink;                   /* 60..63 */
  uint32_t dest_ip;                /* 64..67 */
  uint16_t dest_port;              /* 68..69 */
  uint16_t proto;                  /* 70..71 */
  uint32_t ev_m_gen;               /* 72..75 */
  uint32_t reserved;               /* 76..79 (=0) */
  uint64_t picker_space_epoch;     /* 80..87 */
  uint8_t photo_cid[32];           /* 88..119 */
};

struct cap32_mint_req {
  uint64_t ticket_id;      /* 0..7 */
  uint32_t dst_dom_id;     /* 8..11 */
  uint32_t obj_meta_epoch; /* 12..15 */
  uint64_t dst_dom_gen;    /* 16..23 */
  uint64_t space_id;       /* 24..31 */
  uint64_t obj_id;         /* 32..39 */
  uint64_t obj_ver;        /* 40..47 */
  uint64_t expiry_ms;      /* 48..55 */
  uint32_t sink;           /* 56..59 */
  uint32_t dest_ip;        /* 60..63 */
  uint8_t photo_cid[32];   /* 64..95 */
};

struct egress_snapshot {
  uint64_t egress_epoch;  /* 0..7 */
  uint32_t dest_ip;       /* 8..11 */
  uint16_t dest_port;     /* 12..13 */
  uint16_t proto;         /* 14..15 */
  uint32_t zone_mask;     /* 16..19 */
  uint32_t max_req_bytes; /* 20..23 */
  uint32_t flags;         /* 24..27 */
  uint32_t ev_m_gen;      /* 28..31 */
};

struct cap_inp_event {
  uint16_t type;         /* 0..1 */
  uint16_t code;         /* 2..3 */
  uint32_t value;        /* 4..7 */
  uint64_t t_us;         /* 8..15 */
  uint64_t in_seq;       /* 16..23 */
  uint64_t overflow_cnt; /* 24..31 */
};

_Static_assert(sizeof(struct consent_ticket_req) == 120, "consent_ticket_req must be 120 bytes");
_Static_assert(sizeof(struct cap32_mint_req) == 96, "cap32_mint_req must be 96 bytes");
_Static_assert(sizeof(struct afs_ticket_prov) == 64, "afs_ticket_prov must be 64 bytes");
_Static_assert(sizeof(struct afs_policy_info) == 72, "afs_policy_info must be 72 bytes");
_Static_assert(sizeof(struct afs_mut_plan) == 176, "afs_mut_plan must be 176 bytes");
_Static_assert(sizeof(struct egress_snapshot) == 32, "egress_snapshot must be 32 bytes");
_Static_assert(sizeof(struct cap_inp_event) == 32, "cap_inp_event must be 32 bytes");

/* V2.1 SYS_KEYSTORE_OP (27) opcodes, masks & OutcomeCode returned in RDX (Section 2.4). */
#define KS_OP_COUNTER_READ 1u
#define KS_OP_CAP_MINT 3u
#define KS_OP_AOSK_RECONCILE 5u
#define KS_OP_AOSK_RESERVE 6u
#define KS_OP_AOSK_SEAL_BLOCK 7u
#define KS_OP_AOSK_UNSEAL_BLOCK 8u
#define KS_OP_AOSK_STAGE_ROOT 9u
#define KS_OP_AOSK_COMMIT 10u
#define KS_OP_AOSK_ABORT 11u
#define KS_OP_AOSK_GENESIS 12u
#define KS_OP_MASK_INIT ((1u << 1) | (1u << 2) | (1u << 3) | (1u << 4))
#define KS_OP_MASK_R3                                                                              \
  ((1u << 5) | (1u << 6) | (1u << 7) | (1u << 8) | (1u << 9) | (1u << 10) | (1u << 11) |           \
   (1u << 12) | (1u << 13))
#define KS_OP_MASK_ALL (KS_OP_MASK_INIT | KS_OP_MASK_R3)
#define BOOT_OK 0u
#define BOOT_ERR_CLEAN 1u
#define BOOT_COMMITTED_REPAIR 3u

#endif
