# Cryptographic Timestamp Proof — paper_integral-beilinson-regulators-modular-motives (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_integral-beilinson-regulators-modular-motives (v2)`
- **Proof Package Generated:** `2026-12-23 15:04:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c816517419c582fa9f9094b7825b6ac718ef8f9d68f8c8fa42d1be490859e8ac`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:04:12 UTC** (signed by DigiCert, serial `0x4E89BFE56AF292D5576B1C03C3D5549A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `integral_beilinson_regulators_modular_motives_v2_frozen.pdf` | 573,992 | `11c9fd184ae756d4bd4ee8b6bc037aa0217901db919a2b91cb6485cd27ef4468` |
| `integral_beilinson_regulators_modular_motives_v2_source.zip` | 22,480 | `ffd612850a496a7a826515191425ff90d90e46b235cdf4f052e90b809b427c93` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c816517419c582fa9f9094b7825b6ac718ef8f9d68f8c8fa42d1be490859e8ac`) at **`2026-12-23 15:04:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `integral_beilinson_regulators_modular_motives_v2_frozen.pdf.tsr` certifies `integral_beilinson_regulators_modular_motives_v2_frozen.pdf` (SHA-256 `11c9fd184ae756d4bd4ee8b6bc037aa0217901db919a2b91cb6485cd27ef4468`) at **`2026-12-23 15:04:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c816517419c582fa9f9094b7825b6ac718ef8f9d68f8c8fa42d1be490859e8ac`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `integral_beilinson_regulators_modular_motives_v2_frozen.pdf.ots` certifies `integral_beilinson_regulators_modular_motives_v2_frozen.pdf` (SHA-256 `11c9fd184ae756d4bd4ee8b6bc037aa0217901db919a2b91cb6485cd27ef4468`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25569092
- **GitHub:** https://github.com/david44hello/paper_integral-beilinson-regulators-modular-motives/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25569092`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_integral-beilinson-regulators-modular-motives/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_integral-beilinson-regulators-modular-motives`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_integral-beilinson-regulators-modular-motives (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `integral_beilinson_regulators_modular_motives_v2_frozen.pdf` and `integral_beilinson_regulators_modular_motives_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
