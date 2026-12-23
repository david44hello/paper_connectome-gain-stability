# Cryptographic Timestamp Proof — paper_connectome-gain-stability (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_connectome-gain-stability (v4)`
- **Proof Package Generated:** `2026-12-23 02:48:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `749fe3cbe37875bb09d8c33b418fb23c6522fb9514280c0b47afefa856620bcd`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:48:12 UTC** (signed by DigiCert, serial `0x95562DC5AF9984678DB62FEDC5CAC3E7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:48 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `connectome_gain_stability_v4.pdf` | 1,051,423 | `c4a5f47aa6443badd8b806f9c8ebc780bb212110b795404ff53d18968004a49c` |
| `connectome_gain_stability_v4.tex` | 108,673 | `2c29e033277e18a63a8ce03e7ae493246d8ac4d1458a3df7a4e49cdf7b4212de` |
| `connectome_gain_stability_v4_source.zip` | 243,217 | `ff7ff65bb6d31b419987c716f561dd818bd2d447d8281e83c9476d23ca261c6f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `749fe3cbe37875bb09d8c33b418fb23c6522fb9514280c0b47afefa856620bcd`) at **`2026-12-23 02:48:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `connectome_gain_stability_v4.pdf.tsr` certifies `connectome_gain_stability_v4.pdf` (SHA-256 `c4a5f47aa6443badd8b806f9c8ebc780bb212110b795404ff53d18968004a49c`) at **`2026-12-23 02:48:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `749fe3cbe37875bb09d8c33b418fb23c6522fb9514280c0b47afefa856620bcd`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `connectome_gain_stability_v4.pdf.ots` certifies `connectome_gain_stability_v4.pdf` (SHA-256 `c4a5f47aa6443badd8b806f9c8ebc780bb212110b795404ff53d18968004a49c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:48 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549541
- **GitHub:** https://github.com/david44hello/paper_connectome-gain-stability/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549541`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_connectome-gain-stability/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_connectome-gain-stability`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `connectome_gain_stability_v4.pdf` and `connectome_gain_stability_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
